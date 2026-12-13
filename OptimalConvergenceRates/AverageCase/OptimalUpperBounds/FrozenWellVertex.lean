import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledWellVertex
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenStationaryJets

/-! The two soft slope coordinates add an affine function on a common signed
chart. Every real tensor of order at least two, the angular minima, and the
vertex equations agree throughout the whole admissible center disk. -/

noncomputable section
open Set Metric Complex Filter
open scoped Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem real_jets_of_complex_affine_germ {f g : (Fin 2 → ℂ) → ℂ} {x : Fin 2 → ℝ}
    (A : (Fin 2 → ℂ) →L[ℂ] ℂ) (κ : ℂ)
    (he : f =ᶠ[𝓝 (realSlice x)] fun u ↦ g u+(A u+κ))
    (hg : AnalyticAt ℂ g (realSlice x)) {k : ℕ} (hk : 2 ≤ k) :
    iteratedFDeriv ℝ k (realChartValue f) x = iteratedFDeriv ℝ k (realChartValue g) x := by
  let L := reCLM.comp ((A.restrictScalars ℝ).comp (realSliceMap 2))
  apply iterated_jet_add_affine_of_germ L κ.re _ (analytic_realChartValue hg) hk
  have H := he.comp_tendsto ((realSliceMap 2).continuous.continuousAt (x := x))
  filter_upwards [H] with u hu
  change (f (realSlice u)).re = (g (realSlice u)).re+((A (realSlice u)).re+κ.re)
  rw [show f (realSlice u) = g (realSlice u)+(A (realSlice u)+κ) from hu]
  rfl

theorem well_fields_of_equal_jets {f g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h₃ : iteratedFDeriv ℝ 3 f x = iteratedFDeriv ℝ 3 g x)
    (h₄ : iteratedFDeriv ℝ 4 f x = iteratedFDeriv ℝ 4 g x)
    (e : Fin 2 → ℝ) (c w : ℝ) (p : Bool) :
    wellAngle f e c w x = wellAngle g e c w x ∧
      wellCenterField p f e c w x = wellCenterField p g e c w x := by
  cases p <;> simp [wellCenterField, wellProjection, wellMixed, wellAngle, vertexJets, h₃, h₄]

theorem frozen_signed_well_fields (h : ℕ) {J R t H : ℝ} (hJ : 0 ≤ J) (hR : 0 < R)
    (ht : 0 < t) (hH : 0 < H) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
      (F G : Form ((3+h)+1) (2*d)) {P P' : StoppingInput (3+h)} {l a b δ : ℝ}
      (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) {c B M Q V : ℝ}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
      l ≤ a → a ≤ 2*l → l ≤ b → b ≤ 2*l → P.r/a ≤ η → P'.r/b ≤ η →
      let L (F : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h))
        (projectiveTaylorBlock le_rfl p U F)
      (L G).2 = (L F).2 → ∀ {P₀ r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (s : ℝ),
      0 ≤ P₀ → r/(l*j)*(1+j+|s|)*(P₀+5) ≤ η →
      let f := realChartValue (S.signedProfile hr hj A s)
      let g := realChartValue (S'.signedProfile hr hj A s)
      (∀ k ≥ 2, EqOn (iteratedFDeriv ℝ k g) (iteratedFDeriv ℝ k f) (closedBall 0 P₀)) ∧
        ∀ (e : Fin 2 → ℝ) (c₀ w : ℝ) (proj : Bool) (x : Fin 2 → ℝ), x ∈ closedBall 0 P₀ →
          wellAngle g e c₀ w x = wellAngle f e c₀ w x ∧
            wellCenterField proj g e c₀ w x = wellCenterField proj f e c₀ w x := by
  obtain ⟨ε, hε, Hf⟩ := frozen_target_germ h hJ hR ht hH
  refine ⟨ε/2, by positivity, ?_⟩
  intro d hd p U F G P P' l a b δ hl ha hb hδ c B M Q V S S' hla hal hlb hbl hσ hσ' L hL
    P₀ r j A hr hj hA s hP₀ hscale f g
  let T := signedChartFrame (show r/(a*j) ≠ 0 by positivity) hj.ne' s
  have H := Hf hd p U F G ha hb hδ S S' (by linarith) (by linarith)
    (hσ.trans (by linarith)) (hσ'.trans (by linarith)) hL T a (2/(δ^2*A*r^4))
  have jets (k : ℕ) (hk : 2 ≤ k) : EqOn (iteratedFDeriv ℝ k g) (iteratedFDeriv ℝ k f) (closedBall 0 P₀) := by
    intro x hx
    have hz : realSlice x ∈ ball 0 (P₀+5) := mem_ball_zero_iff.mpr ((norm_realSlice_le x).trans_lt
      ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith)))
    have hh := signed_frame_protected hr hl hla hj hP₀ hscale (realSlice x) hz
    obtain ⟨hg, A', κ, he⟩ := H (realSlice x) (by
      rw [div_self ha.ne', Complex.ofReal_one, one_smul]
      exact hh.trans_lt (by linarith))
    change AnalyticAt ℂ (S.targetSection a (signedChartFrame _ _ s) _) (realSlice x) at hg
    rw [S.targetSection_signed ha hr hj hA s] at hg
    dsimp only [T] at he
    rw [S.targetSection_signed ha hr hj hA s, S'.targetSection_signed ha hr hj hA s] at he
    exact real_jets_of_complex_affine_germ A' κ he hg hk
  exact ⟨jets, fun e c₀ w proj x hx ↦ well_fields_of_equal_jets
    (jets 3 (by decide) hx) (jets 4 (by decide) hx) e c₀ w proj⟩

theorem selected_vertices_eq_of_frozen_fields {f g : (Fin 2 → ℝ) → ℝ}
    {e : Fin 2 → Fin 2 → ℝ} {proj : Fin 2 → Bool} {c w P : ℝ} {x y : Fin 2 → ℝ}
    (hy : y ∈ closedBall 0 P)
    (hfield : ∀ i, EqOn (wellCenterField (proj i) g (e i) c w)
      (wellCenterField (proj i) f (e i) c w) (closedBall 0 P))
    (hzero : ∀ i, wellCenterField (proj i) g (e i) c w y = 0)
    (huniq : ∀ z ∈ closedBall 0 P, (∀ i, wellCenterField (proj i) f (e i) c w z = 0) → z = x) :
    y = x := huniq y hy fun i ↦ (hfield i hy).symm.trans (hzero i)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
