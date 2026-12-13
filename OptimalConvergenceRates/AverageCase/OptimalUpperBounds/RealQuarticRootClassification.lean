import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealQuarticRootFrame
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealQuarticRootNeighborhood

/-! A nonnegative binary quartic with a real double root and outside the pure
fourth-power family has a one-root or a two-root stationary neighborhood. -/

noncomputable section

open Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ
private abbrev Quartic := Fin 5 → ℝ

private theorem neighborhood_one_real_root {q : Quartic} {e : Plane}
    (he : e 0 ^ 2 + e 1 ^ 2 = 1) (hz : binaryQuarticValue q (e 0) (e 1) = 0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q x y) (hfour : ¬ IsFourthPowerQuartic q)
    (hd : (realQuarticAxisRow q e 3)^2 < 4 * realQuarticAxisRow q e 2 * realQuarticAxisRow q e 4) :
    RealQuarticRootNeighborhood q false := by
  obtain ⟨h₀, h₁, h₂, _⟩ := realQuarticAxisRow_at_root he hz hn hfour
  apply real_quartic_root_neighborhood false (fun _ ↦ e) (fun _ ↦ rfl)
    (fun _ ↦ he) (fun _ ↦ h₁) (fun _ ↦ by rw [h₀]; linarith) (fun _ ↦ hz)
  · intro _
    exact ⟨h₂, sub_pos.mpr hd⟩
  · intro h
    contradiction

private theorem neighborhood_two_real_roots {q : Quartic} {e u : Plane}
    (he : e 0 ^ 2 + e 1 ^ 2 = 1) (hu : u 0 ^ 2 + u 1 ^ 2 = 1)
    (hz : binaryQuarticValue q (e 0) (e 1) = 0) (hw : binaryQuarticValue q (u 0) (u 1) = 0)
    (hdet : vertexDet e u ≠ 0) (hn : ∀ x y, 0 ≤ binaryQuarticValue q x y)
    (hfour : ¬ IsFourthPowerQuartic q) :
    RealQuarticRootNeighborhood q true := by
  let v : Fin 2 → Plane := ![e, u]
  have hv (i : Fin 2) : v i 0^2 + v i 1^2 = 1 := by fin_cases i <;> first | exact he | exact hu
  have hr (i : Fin 2) : binaryQuarticValue q (v i 0) (v i 1) = 0 := by
    fin_cases i <;> first | exact hz | exact hw
  have H (i : Fin 2) := realQuarticAxisRow_at_root (hv i) (hr i) hn hfour
  apply real_quartic_root_neighborhood true v (fun h ↦ nomatch h) hv (fun i ↦ (H i).2.1)
    (fun i ↦ by rw [(H i).1]; linarith only [(H i).2.2.1]) hr
  · intro h
    contradiction
  · exact fun _ ↦ abs_pos.mpr hdet

/-- At a double root, the complementary quadratic either has positive discriminant
margin or gives a second real direction with a positive separation margin. -/
theorem real_quartic_double_root_neighborhood {q : Quartic} {e : Plane}
    (he : e 0 ^ 2 + e 1 ^ 2 = 1) (hz : binaryQuarticValue q (e 0) (e 1) = 0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q x y) (hfour : ¬ IsFourthPowerQuartic q) :
    RealQuarticRootNeighborhood q false ∨ RealQuarticRootNeighborhood q true := by
  let a := realQuarticAxisRow q e
  obtain ⟨h₀, h₁, h₂, hd⟩ := realQuarticAxisRow_at_root he hz hn hfour
  rcases hd.lt_or_eq with hpos | hzero
  · exact Or.inl (neighborhood_one_real_root he hz hn hfour hpos)
  right
  let v := -(a 3) / (2 * a 2)
  have Hv : binaryQuarticValue a v 1 = 0 := by
    change a 0 = 0 at h₀
    change a 1 = 0 at h₁
    change a 3 ^ 2 = 4 * a 2 * a 4 at hzero
    have H₂ : a 2 ≠ 0 := h₂.ne'
    unfold binaryQuarticValue
    simp only [h₀, h₁, zero_mul, zero_add, one_pow, mul_one]
    dsimp [v]
    field_simp
    nlinarith only [hzero]
  let X := e 0*v-e 1
  let Y := e 1*v+e 0
  have hxy : binaryQuarticValue q X Y = 0 := by
    have H := realQuarticAxisRow_value q e v 1
    simpa only [X, Y, mul_one] using H.symm.trans Hv
  let d := Real.sqrt (1 + v^2)
  have hdpos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd₂ : d ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  let u : Plane := ![d⁻¹ * X, d⁻¹ * Y]
  have Hu : u 0 ^ 2 + u 1 ^ 2=1 := by
    change (d⁻¹ * X)^2 + (d⁻¹ * Y)^2 = 1
    field_simp
    dsimp [X, Y]
    nlinarith only [hd₂, he, congrArg (fun z : ℝ ↦ z*v^2) he]
  have hr : binaryQuarticValue q (u 0) (u 1) = 0 := by
    change binaryQuarticValue q (d⁻¹ * X) (d⁻¹ * Y) = 0
    rw [binaryQuarticValue_homogeneous, hxy, mul_zero]
  have hdet : vertexDet e u = d⁻¹ := by
    change e 0 * (d⁻¹ * Y) - e 1 * (d⁻¹ * X) = d⁻¹
    dsimp [X, Y]
    nlinarith only [congrArg (fun z : ℝ ↦ d⁻¹*z) he]
  exact neighborhood_two_real_roots he Hu hz hr (hdet.trans_ne (inv_ne_zero hdpos.ne')) hn hfour

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
