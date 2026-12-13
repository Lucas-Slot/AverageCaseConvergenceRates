import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexCorrection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFrame

/-! The projected center equation and the true transverse cubic equation,
with the angular minimum chosen from the quartic at the candidate center. -/

noncomputable section
open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def wellAngle (f : (Fin 2 → ℝ) → ℝ) (e : Fin 2 → ℝ) (c r : ℝ) (x : Fin 2 → ℝ) :=
  selectedAngularSlope c r (vertexJets f e (vertexNormal e) 4 x)

def wellMixed (f : (Fin 2 → ℝ) → ℝ) (e : Fin 2 → ℝ) (c r : ℝ) (x : Fin 2 → ℝ) :=
  mixedCubicAtSlope (vertexJets f e (vertexNormal e) 3 x) (wellAngle f e c r x)

def wellProjection (f : (Fin 2 → ℝ) → ℝ) (e : Fin 2 → ℝ) (c r : ℝ) (x : Fin 2 → ℝ) :=
  vertexDot e x+wellAngle f e c r x*vertexDot (vertexNormal e) x

theorem moving_well_field {P M c : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ r ε K : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < ε ∧ 0 < K ∧
      ∀ {f : (Fin 2 → ℝ) → ℝ} {e : Fin 2 → ℝ} {β : ℝ}, 0 ≤ β → β ≤ ε →
      (he : e 0^2+e 1^2=1) → (∀ x ∈ closedBall 0 P, AnalyticAt ℝ f x) →
      (∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M) →
      (∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 4 f x‖ ≤ M) →
      (∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 5 f x‖ ≤ β) →
      let n := vertexNormal e
      let q := vertexJets f e n 4 0
      q 1=0 → 3*c ≤ 2*q 2-4*q 0 →
      (∀ x ∈ closedBall 0 P, AngularChart c r (vertexJets f e n 4 x)) ∧ wellAngle f e c r 0 = 0 ∧
      ∀ x ∈ closedBall 0 P, ∀ y ∈ closedBall 0 P,
        |wellProjection f e c r x-wellProjection f e c r y-vertexDot e (x-y)| ≤ K*β*‖x-y‖ ∧
        |wellMixed f e c r x-wellMixed f e c r y-2*q 2*vertexDot n (x-y)| ≤ K*β*‖x-y‖ := by
  let r := min 1 (c/(34*(M+1)))
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hr₁ : r ≤ 1 := min_le_left ..
  let ε := min (c*r/(P+1)) (c/(6*(P+1)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let K := 1+P+15*M*(P/c)+45*M*(20/c)+2*(P/c)+40*P/c
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨r,ε,K,hr,hr₁,hε,hK,?_⟩
  intro f e β hβ hβε he hf h₃ h₄ h₅ n q hq hcurv
  let D := closedBall (0 : Fin 2 → ℝ) P
  have hzero : (0 : Fin 2 → ℝ) ∈ D := mem_closedBall_self hP
  obtain ⟨he₁,hn₁⟩ := vertexFrame_norm he
  let b := vertexJets f e n 3
  let Q := vertexJets f e n 4
  have hqL (x) (hx : x ∈ D) (y) (hy : y ∈ D) : ‖Q x-Q y‖ ≤ β*‖x-y‖ :=
    vertexJets_lipschitz (convex_closedBall _ _) hf h₅ he₁ hn₁ hx hy
  have hqP (x) (hx : x ∈ D) (i : Fin 5) : |Q x i-q i| ≤ β*P := by
    have H := hqL x hx 0 hzero
    rw [sub_zero] at H
    exact (norm_le_pi_norm (Q x-q) i).trans (H.trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hβ))
  have hslot (x) (hx : x ∈ D) : |Q x 1| ≤ β*P := by simpa only [hq,sub_zero] using hqP x hx 1
  have hP₁ : 0 < P+1 := by positivity
  have hβr : β*P ≤ c*r := by
    have hh := (le_div_iff₀ hP₁).mp (hβε.trans (min_le_left ..))
    nlinarith only [hh,hβ]
  have hβc : 6*(β*P) ≤ c := by
    have hh := (le_div_iff₀ (by positivity : 0 < 6*(P+1))).mp (hβε.trans (min_le_right ..))
    nlinarith only [hh,hβ]
  have hbound (x) (hx : x ∈ D) : ‖Q x‖ ≤ M := (vertexRows_norm he₁ hn₁ _).trans (h₄ x hx)
  have hchart (x) (hx : x ∈ D) : AngularChart c r (Q x) := by
    apply angularChart_of_coefficients (hbound x hx) hr₁ _ _ ((hslot x hx).trans hβr)
    · have h := (le_div_iff₀ (by positivity : 0 < 34*(M+1))).mp (min_le_right .. : r ≤ c/(34*(M+1)))
      nlinarith only [h,hr]
    · have h₀ := (abs_le.mp (hqP x hx 0)).2
      have h₂ := (abs_le.mp (hqP x hx 2)).1
      linarith
  have hs (x) (hx : x ∈ D) : |wellAngle f e c r x| ≤ β*P/c := by
    apply (le_div_iff₀ hc).mpr
    have h := (selectedAngularSlope_spec hr hc (hchart x hx)).2.2.1.trans (hslot x hx)
    simpa only [mul_comm _ c] using (show c * |wellAngle f e c r x| ≤ β*P from h)
  have ha₀ : wellAngle f e c r 0=0 := by
    have H := (selectedAngularSlope_spec hr hc (hchart 0 hzero)).2.2.1
    change c*|wellAngle f e c r 0| ≤ |q 1| at H
    rw [hq,abs_zero] at H
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right H hc) (abs_nonneg _))
  refine ⟨hchart,ha₀,?_⟩
  intro x hx y hy
  have haL := (selectedAngularSlope_lipschitz hr hr₁ hc (hchart y hy) (hchart x hx)).trans
    (mul_le_mul_of_nonneg_left (hqL x hx y hy) (by positivity))
  change |wellAngle f e c r x-wellAngle f e c r y| ≤ _ at haL
  have h₁ := mul_le_mul (hs x hx) (vertexDot_bound hn₁ (x-y)) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul haL ((vertexDot_bound hn₁ y).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (by norm_num)))
    (abs_nonneg _) (by positivity)
  constructor
  · rw [show wellProjection f e c r x-wellProjection f e c r y-vertexDot e (x-y) =
      wellAngle f e c r x*vertexDot n (x-y)+(wellAngle f e c r x-wellAngle f e c r y)*vertexDot n y by
        simp only [wellProjection,vertexDot_sub,n]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have hK' : 2*(P/c)+40*P/c ≤ K := by
      dsimp only [K]
      linarith only [show 0 ≤ 1+P+15*M*(P/c)+45*M*(20/c) by positivity]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hβ) (norm_nonneg (x-y))
    dsimp only [n]
    apply (add_le_add h₁ h₂).trans
    convert hh using 1 <;> ring
  · have H := mixed_vertex_row_error D Q b (fun w ↦ 2*q 2*vertexDot n w) hc hr hr₁ hM
      (by positivity : 0 ≤ β*P/c) (fun u hu ↦ (vertexRows_norm he₁ hn₁ _).trans (h₃ u hu))
      (fun u hu v hv ↦ vertexJets_lipschitz (convex_closedBall _ _) hf h₄ he₁ hn₁ hu hv)
      hqL hchart (fun u hu ↦ (hslot u hu).trans_eq (by field_simp)) (ζ := β*P)
      (fun u hu v hv ↦ by
        have h := vertexJets_affine_error (k := 3) hP hβ hf h₅ he₁ hn₁ hu hv
        have hh := (norm_le_pi_norm _ (1:Fin 4)).trans h
        change |b u 1-b v 1-vertexRows e n (fderiv ℝ (iteratedFDeriv ℝ 3 f) 0 (u-v)) 1| ≤ _ at hh
        simpa only [mixed_vertex_translation (hf _ hzero) he,hq, mul_zero,zero_mul,zero_add,n,q] using hh)
      x hx y hy
    apply H.trans
    have hK' : P+15*M*(P/c)+45*M*(20/c) ≤ K := by
      dsimp only [K]
      linarith only [show 0 ≤ 1+2*(P/c)+40*P/c by positivity]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hβ) (norm_nonneg (x-y))
    convert hh using 1 <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
