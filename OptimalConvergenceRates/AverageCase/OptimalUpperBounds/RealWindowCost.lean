import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MixedWindowRegularity
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWindowHeight

/-! # A measurable real-well height in the original mixed coordinates

The cutoff on the complement, the curvature test and the physical fifth are included
in the height itself. Every direction passing the tests contributes to the maximum.
The bound is quadratic in the thickening of the selected center. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def mixedRealWellTest {h d : ℕ} (hd : 4 ≤ 2 * d)
    (denom : MvPolynomial (Fin (3 + h)) ℝ)
    (j e H l B₀ ε η : ℝ) (Y : Set (VerticalFlagComplement h hd → ℝ)) :
    Set (MixedWellOutput h hd × (Fin 2 → ℝ)) :=
  {z | let b := z.1.1
       let q := z.1.2.1
       let m := z.1.2.2.2
       let i := middleHardIndex h
       let J := verticalFlagPolynomial h hd b
       b ∈ Y ∧ mixedHardAdmissible J i H l ∧ η ≤ |q 0| ∧
         m ∈ rawFifthWindow d denom J 1 i (signedFifthDirection j e z.2) l B₀ ε}

theorem mixedRealWellTest_measurable {h d : ℕ} (hd : 4 ≤ 2 * d)
    (denom : MvPolynomial (Fin (3 + h)) ℝ)
    (j e H l B₀ ε η : ℝ) {Y : Set (VerticalFlagComplement h hd → ℝ)} (hY : MeasurableSet Y) :
    MeasurableSet (mixedRealWellTest hd denom j e H l B₀ ε η Y) := by
  let Ω := MixedWellOutput h hd × (Fin 2 → ℝ)
  have hb : Measurable (fun z : Ω ↦ z.1.1) := measurable_fst.comp measurable_fst
  have hq : Measurable (fun z : Ω ↦ z.1.2.1) := by fun_prop
  have hm : Measurable (fun z : Ω ↦ z.1.2.2.2) := by fun_prop
  have hdir : Measurable (signedFifthDirection j e) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact (measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1))
    · exact measurable_pi_apply 1
  have hu : Measurable (fun z : Ω ↦ signedFifthDirection j e z.2) :=
    hdir.comp measurable_snd
  exact (hY.preimage hb).inter (((measurableSet_mixedHardAdmissible hd _ H l).preimage hb).inter
    ((measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_pi_apply 0).comp hq))).inter
      (measurableSet_mixedFifthWindow hd denom _ hb hu hm l B₀ ε)))

def mixedRealWellHeight {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool)
    (denom : MvPolynomial (Fin (3 + h)) ℝ)
    (j e H l B₀ ε η D B P K R τ δ s : ℝ) (Y : Set (VerticalFlagComplement h hd → ℝ)) :
    MixedWellOutput h hd → ℝ≥0∞ :=
  realWindowHeight two (fun x ↦ x.2.1) (fun x ↦ x.2.2.1)
    (mixedRealWellTest hd denom j e H l B₀ ε η Y) D B P K R τ δ s

theorem mixedRealWellHeight_measurable {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool)
    (denom : MvPolynomial (Fin (3 + h)) ℝ) (j e H l B₀ ε η D B P K R τ δ s : ℝ)
    {Y : Set (VerticalFlagComplement h hd → ℝ)} (hY : MeasurableSet Y) :
    Measurable (mixedRealWellHeight hd two denom j e H l B₀ ε η D B P K R τ δ s Y) :=
  measurable_realWindowHeight two (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (mixedRealWellTest_measurable hd denom j e H l B₀ ε η hY) D B P K R τ δ s

theorem mixedRealWellHeight_of_direction {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool)
    (denom : MvPolynomial (Fin (3 + h)) ℝ) {j e H l B₀ ε η D B P K R τ δ s : ℝ}
    {Y : Set (VerticalFlagComplement h hd → ℝ)}
    {b : VerticalFlagComplement h hd → ℝ} {q : Fin 5 → ℝ} {z : RealWellSlice} {m u : Fin 2 → ℝ}
    (hb : b ∈ Y) (hh : mixedHardAdmissible (verticalFlagPolynomial h hd b) (middleHardIndex h) H l)
    (hη : η ≤ |q 0|) (hw : ShallowOutputWindows (z.2.2.1, z.2.1, q) z.2.2.2 u D B τ)
    (hv : realVertexWindow two q z u D B P τ δ s)
    (hf : m ∈ rawFifthWindow d denom (verticalFlagPolynomial h hd b) 1 (middleHardIndex h)
      (signedFifthDirection j e u) l B₀ ε) :
    ENNReal.ofReal (K*τ^3/max τ |measuredTransverseMinimum u (z.2.2.1, z.2.1, q) R|) ≤
      mixedRealWellHeight hd two denom j e H l B₀ ε η D B P K R τ δ s Y (b,q,z,m) :=
  realWindowHeight_of_mem two (x := (b,q,z,m))
    (q := fun x : MixedWellOutput h hd ↦ x.2.1) (z := fun x ↦ x.2.2.1)
    (W := mixedRealWellTest hd denom j e H l B₀ ε η Y) hw hv ⟨hb, hh, hη, hf⟩

theorem realWindowMoment_thickening (two : Bool) (D B P K τ δ s : ℝ) :
    realWindowMoment two D B P K τ δ s = δ^2*realWindowMoment two D B P K τ 1 s := by
  cases two <;> simp [realWindowMoment] <;> ring

/-- The measured height, with the original physical fifth imposed at its maximizing direction. -/
theorem signed_real_well_height_mean {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool)
    (denom : MvPolynomial (Fin (3 + h)) ℝ) (j e : ℝ)
    {D B P R K τ δ s H l ε θ η B₀ L : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hK : 0 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hδ : 0 ≤ δ)
    (hs : 0 < s) (hL : 0 < L) (hl : 0 < l) (hB₀ : 0 ≤ B₀) (hH : 0 < H)
    (hη : 0 < η) (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hshallow : B * τ ^ 2 ≤ η / 4)
    {Y : Set (VerticalFlagComplement h hd → ℝ)} (hY : MeasurableSet Y) :
    let η' := min (1/2) (η/(16*(D+1)))
    let V := ENNReal.ofReal (l*(4*(max 1 B₀)^2)*(H/η'^5*ε)*(1+Real.log θ⁻¹))
    θ ≤ H/η'^5*ε →
      (∫⁻ v, mixedRealWellHeight hd two denom j e H l B₀ ε η D B P K R τ δ s Y
        (signedMixedOutput h hd L v)) ≤ ENNReal.ofReal (δ^2) *
          (ENNReal.ofReal (L^10)*(volume Y*(10*V*ENNReal.ofReal
            (realWindowMoment two D B P K τ 1 s)))) := by
  intro η' V hθ'
  let w := mixedRealWellHeight hd two denom j e H l B₀ ε η D B P K R τ δ s Y
  have hw := mixedRealWellHeight_measurable hd two denom j e H l B₀ ε η D B P K R τ δ s hY
  have bound := signed_real_window_mean h d hd two denom j e hD hB hP hK hτ hτ₁ hδ hs hL hl
    hB₀ hH hη hε hθ hθ₁ hshallow Y hY w hw hθ' (R := R)
  have hbound := bound (by
    intro b q z m hn
    obtain ⟨u, hwin, hv, hpass, hheight⟩ := realWindowHeight_witness two
      (q := fun x : MixedWellOutput h hd ↦ x.2.1) (z := fun x ↦ x.2.2.1)
      (W := mixedRealWellTest hd denom j e H l B₀ ε η Y) (x := (b,q,z,m)) hn
    exact ⟨hpass.1, hpass.2.1, hpass.2.2.1, u, hwin, hv, hpass.2.2.2, hheight.le⟩)
  apply hbound.trans_eq
  rw [realWindowMoment_thickening two D B P K τ δ s, ENNReal.ofReal_mul (sq_nonneg δ)]
  have factor (a b c t m : ℝ≥0∞) : a * (b * (c * (t * m))) = t * (a * (b * (c * m))) := by
    rw [mul_left_comm c t m, mul_left_comm b t (c * m), mul_left_comm a t (b * (c * m))]
  exact factor _ _ (10 * V) _ _

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
