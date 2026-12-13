import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingWellField
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexRowSystem

/-! A common center for the actual cubic and quartic fields. A single well uses
the center projection and the transverse cubic at the same angular minimum.
Two wells use their two transverse cubics. -/

noncomputable section
open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def NondegenerateWell (f : (Fin 2 → ℝ) → ℝ) (e : Fin 2 → ℝ) (c : ℝ) : Prop :=
  let q := vertexJets f e (vertexNormal e) 4 0
  e 0 ^ 2 + e 1 ^ 2 = 1 ∧ q 1 = 0 ∧ 3*c ≤ 2*q 2 - 4*q 0

def wellLinearRow (projection : Bool) (f : (Fin 2 → ℝ) → ℝ) (e : Fin 2 → ℝ) :=
  if projection then e else
    (2 * vertexJets f e (vertexNormal e) 4 0 2) • vertexNormal e

def wellCenterField (projection : Bool) (f : (Fin 2 → ℝ) → ℝ) (e : Fin 2 → ℝ) (c r : ℝ) :=
  if projection then wellProjection f e c r else wellMixed f e c r

private theorem vertexDot_smul (a : ℝ) (e z : Fin 2 → ℝ) :
    vertexDot (a • e) z = a * vertexDot e z := by
  simp [vertexDot]; ring

/-- All scales are chosen before the analytic profile. The radius budget uses
only the origin jets and the determinant bound, so the disk derivative bound
may depend on that radius. -/
theorem real_well_vertex_with_charts {P B M κ c : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hκ : 0 < κ) (hc : 0 < c)
    (hsize : (2 * max 1 (2*B) / κ) * B ≤ P/2) :
    ∃ r η T : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < η ∧ 0 < T ∧
      ∀ (f : (Fin 2 → ℝ) → ℝ) (proj : Fin 2 → Bool) (e : Fin 2 → Fin 2 → ℝ),
      (∀ i, NondegenerateWell f (e i) c) →
      (κ ≤ |vertexDet (wellLinearRow (proj 0) f (e 0)) (wellLinearRow (proj 1) f (e 1))|) →
      (∀ x ∈ closedBall 0 P, AnalyticAt ℝ f x) →
      ‖iteratedFDeriv ℝ 3 f 0‖ ≤ B → ‖iteratedFDeriv ℝ 4 f 0‖ ≤ B →
      (∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M) →
      (∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 4 f x‖ ≤ M) →
      (∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 5 f x‖ ≤ η) →
      (∀ i, ∀ y ∈ closedBall 0 P, AngularChart c r (vertexJets f (e i) (vertexNormal (e i)) 4 y)) ∧
      ∃ x ∈ closedBall 0 P, ‖x‖ ≤ 2*((2 * max 1 (2*B) / κ)*B) ∧
        (∀ i, wellCenterField (proj i) f (e i) c r x = 0) ∧
        (∀ i, let q := vertexJets f (e i) (vertexNormal (e i)) 4 x
              let s := wellAngle f (e i) c r x
              s ∈ Icc (-r) r ∧ angularQuarticSlope q s = 0 ∧ c ≤ angularQuarticCurvature q s ∧
                IsMinOn (angularQuarticValue q) (Icc (-r) r) s) ∧
        (∀ y ∈ closedBall 0 P, ∀ i, |wellCenterField (proj i) f (e i) c r y| ≤ T*‖y-x‖) ∧
        ∀ y ∈ closedBall 0 P, (∀ i, wellCenterField (proj i) f (e i) c r y = 0) → y = x := by
  obtain ⟨r, ε, K, hr, hr₁, hε, hK, field⟩ := moving_well_field hP hM hc
  let U := max 1 (2*B)
  have hU : 0 < U := zero_lt_one.trans_le (le_max_left ..)
  let I := 2*U/κ
  have hI : 0 < I := by dsimp [I]; positivity
  let η := min ε (1/(2*I*K))
  have hη : 0 < η := lt_min hε (by positivity)
  have hcontract : I*(K*η) ≤ 1/2 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2*I*K)).mp (min_le_right .. : η ≤ 1/(2*I*K))
    linarith only [H]
  refine ⟨r, η, 2*U+K*η, hr, hr₁, hη, by positivity, ?_⟩
  intro f proj e hw hd hf hb₃ hb₄ h₃ h₄ h₅
  let row (i : Fin 2) := wellLinearRow (proj i) f (e i)
  let F (i : Fin 2) := wellCenterField (proj i) f (e i) c r
  have hfield (i : Fin 2) := field hη.le (min_le_left .. : η ≤ ε) (hw i).1 hf h₃ h₄ h₅
    (hw i).2.1 (hw i).2.2
  have hrow (i : Fin 2) : ‖row i‖ ≤ U := by
    obtain ⟨he, hn⟩ := vertexFrame_norm (hw i).1
    dsimp only [row, wellLinearRow]
    split
    · exact he.trans (le_max_left ..)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have hh := (norm_le_pi_norm (vertexJets f (e i) (vertexNormal (e i)) 4 0) 2).trans
        ((vertexRows_norm he hn _).trans hb₄)
      exact ((mul_le_of_le_one_right (by positivity) hn).trans
        (mul_le_mul_of_nonneg_left hh (by norm_num))).trans (le_max_right ..)
  have h₀ (i : Fin 2) : |F i 0| ≤ B := by
    obtain ⟨he, hn⟩ := vertexFrame_norm (hw i).1
    dsimp only [F, wellCenterField]
    split
    · simpa [wellProjection, vertexDot] using hB
    · rw [wellMixed, (hfield i).2.1]
      simpa [mixedCubicAtSlope, mixedCubicTilt] using
        (norm_le_pi_norm (vertexJets f (e i) (vertexNormal (e i)) 3 0) 1).trans
          ((vertexRows_norm he hn _).trans hb₃)
  have herr (i : Fin 2) (x) (hx : x ∈ closedBall 0 P) (y) (hy : y ∈ closedBall 0 P) :
      |F i x-F i y-vertexDot (row i) (x-y)| ≤ K*η*‖x-y‖ := by
    obtain ⟨hp, hm⟩ := (hfield i).2.2 x hx y hy
    cases hh : proj i <;> simp only [F, row, wellCenterField, wellLinearRow, hh,
      Bool.false_eq_true, if_false, if_true, vertexDot_smul]
    · exact hm
    · exact hp
  obtain ⟨x, hx, hdist, h₀x, h₁x, huniq⟩ := solve_vertex_rows (F 0) (F 1) hP hκ
    (mul_nonneg hK.le hη.le) (hrow 0) (hrow 1) hd hcontract hsize (h₀ 0) (h₀ 1)
    (fun x hx y hy ↦ ⟨herr 0 x hx y hy, herr 1 x hx y hy⟩)
  have hzero (i : Fin 2) : F i x = 0 := by
    fin_cases i
    · exact h₀x
    · exact h₁x
  refine ⟨fun i ↦ (hfield i).1, x, hx, hdist, hzero, ?_, ?_, fun y hy h ↦ huniq y hy (h 0) (h 1)⟩
  · intro i
    obtain ⟨hs, hz, _, _, hmin⟩ := selectedAngularSlope_spec hr hc ((hfield i).1 x hx)
    exact ⟨hs, hz, ((hfield i).1 x hx).1 _ hs, hmin⟩
  · intro y hy i
    have H := herr i y hy x hx
    rw [hzero, sub_zero] at H
    have hterm (j : Fin 2) : |row i j * (y-x) j| ≤ U*‖y-x‖ := by
      rw [abs_mul]
      exact mul_le_mul ((norm_le_pi_norm (row i) j).trans (hrow i))
        (norm_le_pi_norm (y-x) j) (abs_nonneg _) hU.le
    have hdot : |vertexDot (row i) (y-x)| ≤ 2*U*‖y-x‖ := by
      apply (abs_add_le ..).trans
      linarith only [hterm 0, hterm 1]
    change |F i y| ≤ _
    rw [← sub_add_cancel (F i y) (vertexDot (row i) (y-x))]
    exact (abs_add_le ..).trans ((add_le_add H hdot).trans_eq (by ring))

theorem real_well_vertex {P B M κ c : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hκ : 0 < κ) (hc : 0 < c)
    (hsize : (2 * max 1 (2*B) / κ) * B ≤ P/2) :
    ∃ r η T : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < η ∧ 0 < T ∧
      ∀ (f : (Fin 2 → ℝ) → ℝ) (proj : Fin 2 → Bool) (e : Fin 2 → Fin 2 → ℝ),
      (∀ i, NondegenerateWell f (e i) c) →
      (κ ≤ |vertexDet (wellLinearRow (proj 0) f (e 0)) (wellLinearRow (proj 1) f (e 1))|) →
      (∀ x ∈ closedBall 0 P, AnalyticAt ℝ f x) →
      ‖iteratedFDeriv ℝ 3 f 0‖ ≤ B → ‖iteratedFDeriv ℝ 4 f 0‖ ≤ B →
      (∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M) →
      (∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 4 f x‖ ≤ M) →
      (∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 5 f x‖ ≤ η) →
      ∃ x ∈ closedBall 0 P, ‖x‖ ≤ 2*((2 * max 1 (2*B) / κ)*B) ∧
        (∀ i, wellCenterField (proj i) f (e i) c r x = 0) ∧
        (∀ i, let q := vertexJets f (e i) (vertexNormal (e i)) 4 x
              let s := wellAngle f (e i) c r x
              s ∈ Icc (-r) r ∧ angularQuarticSlope q s = 0 ∧ c ≤ angularQuarticCurvature q s ∧
                IsMinOn (angularQuarticValue q) (Icc (-r) r) s) ∧
        (∀ y ∈ closedBall 0 P, ∀ i, |wellCenterField (proj i) f (e i) c r y| ≤ T*‖y-x‖) ∧
        ∀ y ∈ closedBall 0 P, (∀ i, wellCenterField (proj i) f (e i) c r y = 0) → y = x := by
  obtain ⟨r, η, T, hr, hr₁, hη, hT, hs⟩ := real_well_vertex_with_charts hP hB hM hκ hc hsize
  refine ⟨r, η, T, hr, hr₁, hη, hT, ?_⟩
  intro f proj e hw hd hf hb₃ hb₄ h₃ h₄ h₅
  exact (hs f proj e hw hd hf hb₃ hb₄ h₃ h₄ h₅).2

theorem one_well_vertex_det {f : (Fin 2 → ℝ) → ℝ} {e : Fin 2 → ℝ}
    (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    vertexDet (wellLinearRow true f e) (wellLinearRow false f e) =
      2 * vertexJets f e (vertexNormal e) 4 0 2 := by
  let a := 2 * vertexJets f e (vertexNormal e) 4 0 2
  change vertexDet e (a • vertexNormal e) = a
  simpa [vertexDet, vertexNormal, smul_eq_mul] using
    (show e 0*(a*e 0) - e 1*(a*(-e 1)) = a by nlinarith only [congrArg (fun t : ℝ ↦ a*t) he])

theorem two_well_vertex_det (f : (Fin 2 → ℝ) → ℝ) (u v : Fin 2 → ℝ) :
    vertexDet (wellLinearRow false f u) (wellLinearRow false f v) =
      (2 * vertexJets f u (vertexNormal u) 4 0 2) *
      (2 * vertexJets f v (vertexNormal v) 4 0 2) * vertexDet u v := by
  let a := 2 * vertexJets f u (vertexNormal u) 4 0 2
  let b := 2 * vertexJets f v (vertexNormal v) 4 0 2
  change vertexDet (a • vertexNormal u) (b • vertexNormal v) = a*b*vertexDet u v
  simp [vertexDet, vertexNormal, smul_eq_mul]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
