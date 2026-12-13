import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MixedComplementFlagVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledMixedFifthWindow

/-! # Joint measurability of the mixed fifth test

The fixed complement, the two freed coefficients and the tested soft direction all
vary in the Gaussian integral. The Hessian and cubic of the complement are smooth
in its coefficients. Inversion is Borel, including at a singular Hessian. -/

noncomputable section

open Set Metric MeasureTheory Polynomial Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Polynomial of the original Taylor coordinates left after splitting the two mixed slots. -/
abbrev verticalFlagPolynomial (h : ℕ) {d : ℕ} (hd : 4 ≤ 2 * d) :=
  mixedComplementPolynomial hd (softFlagEmbedding h) 1 (packedHardAxis h (middleHardIndex h))
    (packedHardAxis_outside _)

private theorem partial_fderiv_smooth {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → E → F}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f)) :
    ContDiff ℝ ⊤ (Function.uncurry fun x ↦ fderiv ℝ (f x)) := by
  apply ContDiff.fderiv (g := Prod.snd) (m := ⊤) _ contDiff_snd (by simp)
  exact hf.comp (contDiff_fst.fst.prodMk contDiff_snd)

private def coefficientPolynomial {ι : Type*} [Fintype ι] {n : ℕ}
    (m : ι → Fin n →₀ ℕ) (b : ι → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.monomial (m i) (b i)

private theorem complement_smooth {ι : Type*} [Fintype ι] (h : ℕ) (m : ι → Fin (3 + h) →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x : (ι → ℝ) × RealFlagBlock h ↦
      packedFlagJet (h := h) (coefficientPolynomial m x.1) x.2) := by
  have hp : ContDiff ℝ ⊤ (fun x : (ι → ℝ) × RealFlagBlock h ↦ flagRealPacking h x.2) :=
    (flagRealPacking h).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp contDiff_snd
  simp only [packedFlagJet, coefficientPolynomial, map_sum, MvPolynomial.eval_monomial,
    Finsupp.prod]
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul (by fun_prop)
  apply contDiff_prod
  intro j _
  exact ((contDiff_apply ℝ (fun _ : Fin (3 + h) ↦ ℝ) j).comp hp).pow _

private theorem continuous_partial_jets {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E → ℝ) (hf : ContDiff ℝ ⊤ (Function.uncurry f)) :
    Continuous (fun x ↦ fderiv ℝ (fderiv ℝ (f x)) (0 : E)) ∧
      Continuous (fun x ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ (f x))) (0 : E)) := by
  let f₁ (x : X) := fderiv ℝ (f x)
  let f₂ (x : X) := fderiv ℝ (f₁ x)
  have h₁ : ContDiff ℝ ⊤ (Function.uncurry f₁) := partial_fderiv_smooth (f := f) hf
  have h₂ : ContDiff ℝ ⊤ (Function.uncurry f₂) := partial_fderiv_smooth (f := f₁) h₁
  have h₃ := partial_fderiv_smooth (f := f₂) h₂
  have hz : Continuous (fun x : X ↦ (x, (0 : E))) := continuous_id.prodMk continuous_const
  exact ⟨h₂.continuous.comp hz, h₃.continuous.comp hz⟩

private theorem complement_derivatives {ι : Type*} [Fintype ι] (h : ℕ) (m : ι → Fin (3 + h) →₀ ℕ) :
    let g (b : ι → ℝ) := packedFlagJet (h := h) (coefficientPolynomial m b)
    Continuous (fun b ↦ fderiv ℝ (fderiv ℝ (g b)) 0) ∧
      Continuous (fun b ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ (g b))) 0) :=
  continuous_partial_jets (fun b ↦ packedFlagJet (h := h) (coefficientPolynomial m b))
    (complement_smooth h m)

private theorem measurable_hard_inverse (n : ℕ) :
    Measurable (ContinuousLinearMap.inverse (R := ℝ) (M := Fin n → ℝ) (M₂ := Fin n → ℝ)) := by
  let A := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)
  rw [← ContinuousLinearMap.ringInverse_eq_inverse]
  apply measurable_of_restrict_of_restrict_compl (s := {v : A | IsUnit v})
    Units.isOpen.measurableSet
  · exact (continuousOn_iff_continuous_domRestrict.mp
      (differentiableOn_inverse (𝕜 := ℝ) (R := A)).continuousOn).measurable
  · have he : {v : A | IsUnit v}ᶜ.domRestrict Ring.inverse = fun _ ↦ 0 :=
      funext fun v ↦ Ring.inverse_non_unit _ v.property
    rw [he]
    exact measurable_const

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_apply_map {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {T : Ω → E →L[ℝ] F} {v : Ω → E} (hT : Measurable T) (hv : Measurable v) :
    Measurable fun z ↦ T z (v z) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.measurable.comp
    (hT.prodMk hv)

private theorem measurable_parabola_packed {ι : Type*} [Fintype ι] {h : ℕ}
    (α : ι → Fin (3 + h) →₀ ℕ) (j : Fin (1 + h)) {b : Ω → ι → ℝ} {u : Ω → Fin 2 → ℝ} {k : Ω → ℝ}
    (hb : Measurable b) (hu : Measurable u) (hk : Measurable k) :
    let g (x : Ω) := packedFlagJet (h := h) (coefficientPolynomial α (b x))
    Measurable (fun x ↦ realHardTangent (g x) (u x)) ∧
      Measurable (fun x ↦ mixedSectionBend (g x) 1 j (u x) (k x)) := by
  intro g
  obtain ⟨hH, hC⟩ := complement_derivatives h α
  have hM : Continuous (fun z : ι → ℝ ↦
      realHardMatrix (packedFlagJet (h := h) (coefficientPolynomial α z))) := by
    unfold realHardMatrix
    fun_prop
  have hi := ((measurable_hard_inverse (1 + h)).comp hM.measurable).comp hb
  have hrow := (realHardRow (Fin 2 → ℝ) (1 + h)).continuous.measurable
  have hv : Measurable (fun x ↦ realHardTangent (g x) (u x)) :=
    hu.prodMk (measurable_apply_map hi (hrow.comp (measurable_apply_map
      (hH.measurable.comp hb) (hu.prodMk measurable_const)))).neg
  have hw := measurable_apply_map hi (hrow.comp (measurable_apply_map
    (measurable_apply_map (hC.measurable.comp hb) hv) hv))
  have hp := measurable_apply_map hi (measurable_const (a := Pi.single j (1 : ℝ)))
  refine ⟨hv, measurable_const.prodMk ?_⟩
  change Measurable (fun x ↦ (-1/2 : ℝ) • _ - (k x * (u x 1)^2) • _)
  exact (hw.const_smul (-1 / 2 : ℝ)).sub
    ((hk.mul (((measurable_pi_apply 1).comp hu).pow_const 2)).smul hp)

attribute [local irreducible] projectiveParabolaPolynomial

private theorem measurable_parabola_coeff {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (i : ℕ)
    {v y : Ω → Fin n → ℂ} (hv : Measurable v) (hy : Measurable y) :
    Measurable fun z ↦ (projectiveParabolaPolynomial (v z) (y z) Q).coeff i := by
  let K (t : (Fin n → ℂ) × (Fin n → ℂ)) := (projectiveParabolaPolynomial t.1 t.2 Q).coeff i
  have hK : Continuous K :=
    projective_parabola_coeff_continuous (n := n) Prod.fst Prod.snd
      continuous_fst continuous_snd Q i
  have hp : Measurable (fun z : Ω ↦ (v z, y z)) := hv.prodMk hy
  exact hK.measurable.comp hp

/-- Along every measurable straight direction, the coefficients of the denominator are measurable. -/
def MeasurableDenominatorCoefficients {n : ℕ} (D : Ω → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ {v : Ω → Fin n → ℂ}, Measurable v → ∀ i,
    Measurable fun z ↦ (projectiveParabolaPolynomial (v z) 0 (D z)).coeff i

private theorem fixed_denominator_measurable {n : ℕ} (D : MvPolynomial (Fin n) ℝ) :
    MeasurableDenominatorCoefficients (Ω := Ω) (fun _ ↦ D) :=
  fun hv i ↦ measurable_parabola_coeff D i hv measurable_const

private theorem measurable_physical_test {n : ℕ} (d : ℕ) {D : Ω → MvPolynomial (Fin n) ℝ}
    (hD : MeasurableDenominatorCoefficients D) (P : MvPolynomial (Fin n) ℝ)
    {v w : Ω → Fin n → ℂ} (hv : Measurable v) (hw : Measurable w) :
    Measurable fun z ↦ physicalFifthTest d (D z) (v z) (w z) P := by
  have hc (Q : MvPolynomial (Fin n) ℝ) (i : ℕ) {y : Ω → Fin n → ℂ} (hy : Measurable y) :
      Measurable fun z ↦ (projectiveParabolaPolynomial (v z) (y z) Q).coeff i := by
    exact measurable_parabola_coeff Q i hv hy
  have h0 : Measurable (fun _ : Ω ↦ (0 : Fin n → ℂ)) := measurable_const
  by_cases hd : d = 2
  · change Measurable (fun z ↦ physicalFifthTest d (D z) (v z) (w z) P)
    simp only [physicalFifthTest, ite_eq_left hd, quarticPhysicalTest]
    exact ((hc P 5 hw).add (((hD hv 1).div (hD hv 0)).mul
      ((hc P 4 hw).sub (hc P 4 h0)))).sub
        (((((hD hv 2).mul (hc P 3 h0)).add
        ((hD hv 3).mul (hc P 2 h0))).add
        ((hD hv 4).mul (hc P 1 h0))).div (hD hv 0))
  · simpa only [physicalFifthTest, ite_eq_right hd] using hc P 5 hw

private theorem measurable_physical_sum {n : ℕ} (d : ℕ) {D : Ω → MvPolynomial (Fin n) ℝ}
    (hD : MeasurableDenominatorCoefficients D)
    {v w : Ω → Fin n → ℂ} (hv : Measurable v) (hw : Measurable w)
    {ι : Type*} (I : Finset ι) (P : ι → MvPolynomial (Fin n) ℝ) (a : ι → Ω → ℝ)
    (ha : ∀ i, Measurable (a i)) :
    Measurable fun x ↦ physicalFifthTest d (D x) (v x) (w x)
      (∑ i ∈ I, MvPolynomial.C (a i x) * P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using measurable_physical_test d hD 0 hv hw
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi, physicalFifthTest_add, physicalFifthTest_C_mul]
    exact ((continuous_ofReal.measurable.comp (ha i)).mul
      (measurable_physical_test d hD _ hv hw)).add ih

attribute [local irreducible] physicalFifthTest

theorem measurable_mixedFifthSection_family {h d : ℕ} (hd : 4 ≤ 2 * d)
    {D : Ω → MvPolynomial (Fin (3 + h)) ℝ} (hD : MeasurableDenominatorCoefficients D)
    (j : Fin (1 + h)) {b : Ω → VerticalFlagComplement h hd → ℝ}
    {u m : Ω → Fin 2 → ℝ} (hb : Measurable b) (hu : Measurable u) (hm : Measurable m) :
    Measurable fun z ↦ mixedFifthSection d (D z) (verticalFlagPolynomial h hd (b z)) 1 j
      (u z) (m z 0) (m z 1) := by
  let g (z : Ω) := packedFlagJet (verticalFlagPolynomial h hd (b z))
  let v (z : Ω) := realSlice (flagRealPacking h (realHardTangent (g z) (u z)))
  let w (z : Ω) := realSlice (flagRealPacking h (mixedSectionBend (g z) 1 j (u z) (m z 0)))
  have hpack := ((realSliceMap (3 + h)).continuous.comp
    (flagRealPacking h).toContinuousLinearEquiv.continuous).measurable
  let α (i : VerticalFlagComplement h hd) := tangentExponent i.val.val.val.val
  obtain ⟨hv₀,hw₀⟩ := measurable_parabola_packed (h := h) α j hb hu
    ((measurable_pi_apply (0 : Fin 2)).comp hm)
  have hv : Measurable v := hpack.comp hv₀
  have hw : Measurable w := hpack.comp hw₀
  let X := MvPolynomial.X (softFlagEmbedding h 1) (R := ℝ)
  let Y := MvPolynomial.X (packedHardAxis h j) (R := ℝ)
  have hinit := measurable_physical_sum d hD hv hw Finset.univ
    (fun i : VerticalFlagComplement h hd ↦
      MvPolynomial.monomial (tangentExponent i.val.val.val.val) 1)
    (fun i z ↦ b z i) (fun i ↦ (measurable_pi_apply i).comp hb)
  simp only [MvPolynomial.C_mul_monomial, mul_one] at hinit
  change Measurable (fun z ↦ physicalFifthTest d (D z) (v z) (w z)
    (verticalFlagPolynomial h hd (b z) + MvPolynomial.C (m z 0)*(X^2*Y) +
      MvPolynomial.C (m z 1)*(X^3*Y)))
  simp only [physicalFifthTest_add, physicalFifthTest_C_mul]
  exact (hinit.add ((continuous_ofReal.measurable.comp ((measurable_pi_apply 0).comp hm)).mul
    (measurable_physical_test d hD _ hv hw))).add
    ((continuous_ofReal.measurable.comp ((measurable_pi_apply 1).comp hm)).mul
      (measurable_physical_test d hD _ hv hw))

theorem measurableSet_mixedFifthWindow_family {h d : ℕ} (hd : 4 ≤ 2 * d)
    {D : Ω → MvPolynomial (Fin (3 + h)) ℝ} (hD : MeasurableDenominatorCoefficients D)
    (j : Fin (1 + h)) {b : Ω → VerticalFlagComplement h hd → ℝ}
    {u m : Ω → Fin 2 → ℝ} (hb : Measurable b) (hu : Measurable u) (hm : Measurable m) (l B ε : ℝ) :
    MeasurableSet {z | m z ∈
      rawFifthWindow d (D z) (verticalFlagPolynomial h hd (b z)) 1 j (u z) l B ε} := by
  exact (measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp hm))
    measurable_const).inter ((measurableSet_le (continuous_abs.measurable.comp
      ((measurable_pi_apply 1).comp hm)) measurable_const).inter
    (measurableSet_le (continuous_abs.measurable.comp (measurable_const.mul
      (continuous_re.measurable.comp (measurable_mixedFifthSection_family hd hD j hb hu hm))))
      measurable_const))

theorem measurable_mixedFifthSection {h d : ℕ} (hd : 4 ≤ 2 * d)
    (D : MvPolynomial (Fin (3 + h)) ℝ) (j : Fin (1 + h)) {b : Ω → VerticalFlagComplement h hd → ℝ}
    {u m : Ω → Fin 2 → ℝ} (hb : Measurable b) (hu : Measurable u) (hm : Measurable m) :
    Measurable fun z ↦ mixedFifthSection d D (verticalFlagPolynomial h hd (b z)) 1 j
      (u z) (m z 0) (m z 1) :=
  measurable_mixedFifthSection_family hd (fixed_denominator_measurable D) j hb hu hm

theorem measurableSet_mixedFifthWindow {h d : ℕ} (hd : 4 ≤ 2 * d)
    (D : MvPolynomial (Fin (3 + h)) ℝ) (j : Fin (1 + h)) {b : Ω → VerticalFlagComplement h hd → ℝ}
    {u m : Ω → Fin 2 → ℝ} (hb : Measurable b) (hu : Measurable u) (hm : Measurable m) (l B ε : ℝ) :
    MeasurableSet {z | m z ∈
      rawFifthWindow d D (verticalFlagPolynomial h hd (b z)) 1 j (u z) l B ε} :=
  measurableSet_mixedFifthWindow_family hd (fixed_denominator_measurable D) j hb hu hm l B ε

private theorem positive_hard_open {h : ℕ} :
    IsOpen {T : RealFlagBlock h →L[ℝ] RealFlagBlock h →L[ℝ] ℝ |
      ∀ z : Fin (1 + h) → ℝ, z ≠ 0 → 0 < T (0,z) (0,z)} := by
  let S := sphere (0 : Fin (1 + h) → ℝ) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let A := RealFlagBlock h →L[ℝ] RealFlagBlock h →L[ℝ] ℝ
  let bad := {p : A × S | p.1 (0, (p.2 : Fin (1 + h) → ℝ)) (0, (p.2 : Fin (1 + h) → ℝ)) ≤ 0}
  have hw : Continuous (fun p : A × S ↦ ((0 : Fin 2 → ℝ), (p.2 : Fin (1 + h) → ℝ))) :=
    continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)
  have hc : IsClosed bad :=
    isClosed_le ((continuous_fst.clm_apply hw).clm_apply hw) continuous_const
  have he : {T : A | ∀ z : Fin (1 + h) → ℝ, z ≠ 0 → 0 < T (0,z) (0,z)} =
      (Prod.fst '' bad)ᶜ := by
    ext T
    constructor
    · intro hpos
      rintro ⟨⟨T, z⟩, hz, rfl⟩
      have hn : ‖(z : Fin (1 + h) → ℝ)‖ = 1 := by simp [S]
      exact (hpos z (norm_ne_zero_iff.mp (hn ▸ one_ne_zero))).not_ge hz
    · intro hpos z hz
      have hn := norm_pos_iff.mpr hz
      let k := ‖z‖⁻¹
      have hk : 0 < k := inv_pos.mpr hn
      have hw : k • z ∈ S := by
        simp [S, norm_smul, k, hn.ne']
      have hy : 0 < T (0, k • z) (0, k • z) :=
        lt_of_not_ge (fun hh ↦ hpos ⟨(T, ⟨k • z, hw⟩), hh, rfl⟩)
      have hs : ((0 : Fin 2 → ℝ), k • z) = k • (0,z) := Prod.ext (smul_zero k).symm rfl
      simp only [hs, map_smul, smul_apply, smul_eq_mul] at hy
      exact pos_of_mul_pos_right (pos_of_mul_pos_right hy hk.le) hk.le
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl

theorem measurableSet_mixedHardAdmissible {h d : ℕ} (hd : 4 ≤ 2 * d) (j : Fin (1 + h)) (H l : ℝ) :
    MeasurableSet {b | mixedHardAdmissible (verticalFlagPolynomial h hd b) j H l} := by
  let α (i : VerticalFlagComplement h hd) := tangentExponent i.val.val.val.val
  let T (b : VerticalFlagComplement h hd → ℝ) :=
    fderiv ℝ (fderiv ℝ (packedFlagJet (h := h) (verticalFlagPolynomial h hd b))) 0
  have hT : Continuous T := (complement_derivatives h α).1
  let e : RealFlagBlock h := (0, Pi.single j 1)
  have hdiag : Continuous (fun b ↦ T b e e) :=
    (hT.clm_apply continuous_const).clm_apply continuous_const
  exact ((positive_hard_open (h := h)).measurableSet.preimage hT.measurable).inter
    (measurableSet_le hdiag.measurable measurable_const)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
