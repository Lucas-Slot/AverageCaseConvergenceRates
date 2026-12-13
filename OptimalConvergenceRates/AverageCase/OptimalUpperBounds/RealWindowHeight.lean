import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MeasurableCriticalAxes
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedRealWindowMean

/-! # The measurable height of a real-well window

On a measured quartic we take the largest reciprocal transverse height among the
critical directions passing all tests. The same direction must satisfy the depth,
slope, vertex and physical fifth tests. -/

noncomputable section

open Set MeasureTheory Matrix Polynomial
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_coeff_product {f g : Ω → ℝ[X]}
    (hf : ∀ k, Measurable fun x ↦ (f x).coeff k)
    (hg : ∀ k, Measurable fun x ↦ (g x).coeff k) (k : ℕ) :
    Measurable fun x ↦ (f x * g x).coeff k := by
  simp only [coeff_mul]
  exact Finset.measurable_fun_sum _ fun p _ ↦ (hf p.1).mul (hg p.2)

private theorem measurable_linear_power {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (n k : ℕ) : Measurable fun x ↦ ((C (a x) + C (b x) * X) ^ n).coeff k := by
  induction n generalizing k with
  | zero => simp only [pow_zero]; exact measurable_const
  | succ n ih =>
    simp only [pow_succ]
    apply measurable_coeff_product ih
    intro j
    simp only [coeff_add, coeff_C, coeff_C_mul]
    by_cases hj : j = 0
    · subst j
      simpa only [eq_self, ite_true, coeff_X_zero, mul_zero, add_zero] using ha
    · simp only [hj, ↓reduceIte, zero_add]
      fun_prop

private theorem measurable_frame_row (n : ℕ) {u : Ω → Fin 2 → ℝ} (hu : Measurable u)
    {p : Ω → Fin (n + 1) → ℝ} (hp : Measurable p) :
    Measurable fun x ↦ (binaryFormChange n (vertexNormal (u x) 0) (u x 0)
      (vertexNormal (u x) 1) (u x 1)).mulVec (p x) := by
  apply Measurable.of_eval
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.measurable_fun_sum Finset.univ
  intro k _
  apply Measurable.mul _ ((measurable_pi_apply k).comp hp)
  apply measurable_coeff_product
  · exact measurable_linear_power ((measurable_pi_apply 0).comp hu)
      ((measurable_pi_apply 1).comp hu) _
  · exact measurable_linear_power ((measurable_pi_apply 1).comp hu).neg
      ((measurable_pi_apply 0).comp hu) _

private theorem measurable_vertexNormal {u : Ω → Fin 2 → ℝ} (hu : Measurable u) :
    Measurable fun x ↦ vertexNormal (u x) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact ((measurable_pi_apply 1).comp hu).neg
  · exact (measurable_pi_apply 0).comp hu

theorem measurable_measuredTransverseMinimum {u : Ω → Fin 2 → ℝ} {q : Ω → BinaryJetBlocks}
    (hu : Measurable u) (hq : Measurable q) (R : ℝ) :
    Measurable fun x ↦ measuredTransverseMinimum (u x) (q x) R := by
  have hc := measurable_frame_row 3 hu (measurable_fst.comp (measurable_snd.comp hq))
  have hd := measurable_frame_row 4 hu (measurable_snd.comp (measurable_snd.comp hq))
  apply Measurable.add ((measurable_pi_apply 0).comp
    (measurable_frame_row 2 hu (measurable_fst.comp hq)))
  apply (vertex_transverse_offset_continuous R).measurable.comp
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact (measurable_pi_apply (0 : Fin 4)).comp hc
  · exact (measurable_pi_apply (1 : Fin 4)).comp hc
  · exact (measurable_pi_apply 0).comp hd
  · exact (measurable_pi_apply 1).comp hd
  · exact (measurable_pi_apply 2).comp hd

theorem measurableSet_shallowOutputWindows {q : Ω → BinaryJetBlocks} {u g : Ω → Fin 2 → ℝ}
    (hq : Measurable q) (hg : Measurable g) (hu : Measurable u) (D B τ : ℝ) :
    MeasurableSet {x | ShallowOutputWindows (q x) (g x) (u x) D B τ} := by
  have hQ := measurable_snd.comp (measurable_snd.comp hq)
  have hJ := measurable_frame_row 2 hu (measurable_fst.comp hq)
  have hN := measurable_vertexNormal hu
  have he (x : Ω) : ShallowOutputWindows (q x) (g x) (u x) D B τ ↔
      ‖(q x).2.2‖ ≤ D ∧ (u x 0) ^ 2 + (u x 1) ^ 2 = 1 ∧ quarticSlopePoly (q x).2.2 ≠ 0 ∧
      quarticAngularDerivative (q x).2.2 (u x 0) (u x 1) = 0 ∧
      |binaryQuarticValue (q x).2.2 (u x 0) (u x 1)| ≤ B * τ ^ 2 ∧
      |binaryCubicValue (q x).2.1 (u x 0) (u x 1)| ≤ B * τ ^ 2 ∧
      transverseOutputQuadratic (u x) (q x).1 ∈
        transverseHessianWindow D ((B + 1) * τ) (B * τ ^ 2) ∧
      |vertexDot (u x) (g x)| ≤ B * τ ^ 2 ∧
      |vertexDot (vertexNormal (u x)) (g x)| ≤ (B + 1) * τ := by
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ <;>
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  simp_rw [he]
  simp only [Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))))))
  · exact measurableSet_le hQ.norm measurable_const
  · exact measurableSet_eq_fun (by fun_prop) measurable_const
  · exact measurableSet_quarticSlopePoly_ne_zero.preimage hQ
  · exact measurableSet_eq_fun (by unfold quarticAngularDerivative; fun_prop) measurable_const
  · exact measurableSet_le (by unfold binaryQuarticValue; fun_prop) measurable_const
  · exact measurableSet_le (by unfold binaryCubicValue; fun_prop) measurable_const
  · exact (((measurableSet_Icc.prod measurableSet_Icc).preimage
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).measurable).preimage hJ)
  all_goals exact measurableSet_le (by unfold vertexDot; fun_prop) measurable_const

private theorem measurable_cubic_rows {u v : Ω → Fin 2 → ℝ} {c : Ω → Fin 4 → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hc : Measurable c) :
    Measurable fun x ↦ (cubicHermiteMatrix (u x 0) (u x 1) (v x 0) (v x 1)).mulVec (c x) := by
  apply Measurable.of_eval
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.measurable_fun_sum Finset.univ
  intro j _
  apply Measurable.mul _ ((measurable_pi_apply j).comp hc)
  fin_cases i <;> fin_cases j <;> dsimp [cubicHermiteMatrix] <;> fun_prop

private theorem measurableSet_realVertexWindow (two : Bool) {q : Ω → Fin 5 → ℝ}
    {z : Ω → RealWellSlice} {u : Ω → Fin 2 → ℝ} (hq : Measurable q) (hz : Measurable z)
    (hu : Measurable u) (D B P τ δ s : ℝ) :
    MeasurableSet {x | realVertexWindow two (q x) (z x) (u x) D B P τ δ s} := by
  have hc := measurable_fst.comp (measurable_snd.comp hz)
  have hp := measurable_fst.comp hz
  cases two
  · apply MeasurableSet.inter _ (measurableSet_Icc.preimage
      (measurable_cubic_rows hu (measurable_vertexNormal hu) hc))
    apply (measurableSet_le hp.norm measurable_const).inter
    exact measurableSet_le (show Measurable (fun x ↦ |u x 0 * (z x).1 0 + u x 1 * (z x).1 1|)
      by fun_prop) measurable_const
  · let S := {v : Ω × (Fin 2 → ℝ) | (v.2 0) ^ 2 + (v.2 1) ^ 2 = 1 ∧
        s ≤ |vertexDet (u v.1) v.2| ∧ ‖(z v.1).1‖ ≤ P ∧
        (z v.1).2.1 ∈ realCubicWindow (u v.1) v.2 (B * τ ^ 2) δ D δ}
    have hS : MeasurableSet S := by
      dsimp only [S]
      simp only [Set.ofPred_and]
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
      · exact measurableSet_eq_fun (by fun_prop) measurable_const
      · exact measurableSet_le measurable_const (by unfold vertexDet; fun_prop)
      · exact measurableSet_le (hp.comp measurable_fst).norm measurable_const
      · exact measurableSet_Icc.preimage (measurable_cubic_rows (hu.comp measurable_fst)
          measurable_snd (hc.comp measurable_fst))
    convert measurableSet_exists_quarticAxis hq hS using 1
    ext x
    change (∃ v, _ ∧ v ∈ quarticCriticalAxes (q x) ∧ _) ↔ ∃ v ∈ quarticCriticalAxes (q x), _
    constructor <;> rintro ⟨v, h₁, h₂, h₃⟩ <;> exact ⟨v, h₂, h₁, h₃⟩

open Classical in
/-- Maximum height among directions satisfying the joint real, vertex and mixed tests. -/
def realWindowHeight (two : Bool) (q : Ω → Fin 5 → ℝ) (z : Ω → RealWellSlice)
    (W : Set (Ω × (Fin 2 → ℝ))) (D B P K R τ δ s : ℝ) (x : Ω) : ℝ≥0∞ :=
  let jets := ((z x).2.2.1, (z x).2.1, q x)
  (quarticCriticalAxes (q x)).sup fun u ↦
    if ShallowOutputWindows jets (z x).2.2.2 u D B τ ∧
        realVertexWindow two (q x) (z x) u D B P τ δ s ∧ (x, u) ∈ W then
      ENNReal.ofReal (K * τ ^ 3 / max τ |measuredTransverseMinimum u jets R|)
    else 0

theorem measurable_realWindowHeight (two : Bool) {q : Ω → Fin 5 → ℝ} {z : Ω → RealWellSlice}
    {W : Set (Ω × (Fin 2 → ℝ))} (hq : Measurable q) (hz : Measurable z) (hW : MeasurableSet W)
    (D B P K R τ δ s : ℝ) : Measurable (realWindowHeight two q z W D B P K R τ δ s) := by
  have hz' : Measurable (fun v : Ω × (Fin 2 → ℝ) ↦ z v.1) := hz.comp measurable_fst
  have hq' : Measurable (fun v : Ω × (Fin 2 → ℝ) ↦ q v.1) := hq.comp measurable_fst
  let J (v : Ω × (Fin 2 → ℝ)) : BinaryJetBlocks := ((z v.1).2.2.1, (z v.1).2.1, q v.1)
  have hJ : Measurable J :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hz'))).prodMk
      ((measurable_fst.comp (measurable_snd.comp hz')).prodMk hq')
  classical
  apply measurable_quarticAxes_sup hq (H := fun v ↦
    if ShallowOutputWindows (J v) (z v.1).2.2.2 v.2 D B τ ∧
        realVertexWindow two (q v.1) (z v.1) v.2 D B P τ δ s ∧ v ∈ W then
      ENNReal.ofReal (K * τ ^ 3 / max τ |measuredTransverseMinimum v.2 (J v) R|) else 0)
  apply Measurable.ite ((measurableSet_shallowOutputWindows hJ (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp hz'))) measurable_snd D B τ).inter
    ((measurableSet_realVertexWindow two hq' hz' measurable_snd D B P τ δ s).inter hW))
    _ measurable_const
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.div measurable_const
  exact measurable_const.max (continuous_abs.measurable.comp
    (measurable_measuredTransverseMinimum measurable_snd hJ R))

omit [MeasurableSpace Ω] in
theorem realWindowHeight_of_mem (two : Bool) {q : Ω → Fin 5 → ℝ} {z : Ω → RealWellSlice}
    {W : Set (Ω × (Fin 2 → ℝ))} {D B P K R τ δ s : ℝ} {x : Ω} {u : Fin 2 → ℝ}
    (h : ShallowOutputWindows ((z x).2.2.1, (z x).2.1, q x) (z x).2.2.2 u D B τ)
    (hv : realVertexWindow two (q x) (z x) u D B P τ δ s) (hm : (x, u) ∈ W) :
    ENNReal.ofReal (K * τ ^ 3 / max τ
        |measuredTransverseMinimum u ((z x).2.2.1, (z x).2.1, q x) R|) ≤
      realWindowHeight two q z W D B P K R τ δ s x := by
  unfold realWindowHeight
  exact (Finset.le_sup (f := _) h.critical.1).trans' (le_of_eq (ite_eq_left ⟨h, hv, hm⟩).symm)

omit [MeasurableSpace Ω] in
theorem realWindowHeight_witness (two : Bool) {q : Ω → Fin 5 → ℝ} {z : Ω → RealWellSlice}
    {W : Set (Ω × (Fin 2 → ℝ))} {D B P K R τ δ s : ℝ} {x : Ω}
    (h : realWindowHeight two q z W D B P K R τ δ s x ≠ 0) :
    ∃ u, ShallowOutputWindows ((z x).2.2.1, (z x).2.1, q x) (z x).2.2.2 u D B τ ∧
      realVertexWindow two (q x) (z x) u D B P τ δ s ∧ (x, u) ∈ W ∧
      realWindowHeight two q z W D B P K R τ δ s x =
        ENNReal.ofReal (K * τ ^ 3 / max τ
        |measuredTransverseMinimum u ((z x).2.2.1, (z x).2.1, q x) R|) := by
  classical
  have hne : (quarticCriticalAxes (q x)).Nonempty :=
    ⟨![0, 1], by simp [quarticCriticalAxes]⟩
  obtain ⟨u, _, he⟩ := Finset.exists_mem_eq_sup (s := quarticCriticalAxes (q x)) hne
    (fun u ↦ if ShallowOutputWindows ((z x).2.2.1, (z x).2.1, q x) (z x).2.2.2 u D B τ ∧
        realVertexWindow two (q x) (z x) u D B P τ δ s ∧ (x, u) ∈ W then
      ENNReal.ofReal (K * τ ^ 3 / max τ
        |measuredTransverseMinimum u ((z x).2.2.1, (z x).2.1, q x) R|) else 0)
  change realWindowHeight two q z W D B P K R τ δ s x = _ at he
  split at he
  · rename_i hpass
    exact ⟨u, hpass.1, hpass.2.1, hpass.2.2, he⟩
  · exact (h he).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
