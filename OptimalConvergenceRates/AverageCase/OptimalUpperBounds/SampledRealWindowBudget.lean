import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWindowMajorant
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowBranch
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWindowDyadicShell
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.UniformSignedObservation

/-! The measured real-well shell at unit micro-scale, including its physical height. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Fixed parameters of the measured real-well window in one shell and truncation order. -/
structure RealWellMeasuredWindow where
  flagBound : ℝ
  retainedBound : ℝ
  fifthBound : ℝ
  hardBound : ℝ
  fifthWidth : ℝ
  derivativeBound : ℝ
  shallowBound : ℝ
  centerBound : ℝ
  heightBound : ℝ
  transverseRadius : ℝ
  thickness : ℝ
  separation : ℝ
  scale : ℝ

def sampledRealWellWindow (κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M : ℝ) (u N : ℕ) :
    RealWellMeasuredWindow :=
  let T := K * (N + 2 : ℝ) ^ u
  let R := transverseWorkingRadius (2 * 8 ^ 6 * V₀) (κ / 4) (2 * (G * Q + X))
  let Y := transverseWeightCost (2 * 8 ^ 6 * V₀) (κ / 4) (2 * (G * Q + X)) T
  let F₅ := (T + 28 ^ 6 * V₀ * X) * C ^ 2
  let χ := C₁ * (F₅ + 1 + (T + 1) * C ^ 2 + (24 / t) ^ 5 * M * G ^ 5 * X + 2 * G)
  { flagBound := 4 * C₀, retainedBound := K₁, fifthBound := B₀, hardBound := 1 + 8 * C₀,
    fifthWidth := χ, derivativeBound := max D V₀ + 1, shallowBound := T + 1, centerBound := X,
    heightBound := 2 * Y, transverseRadius := R, thickness := T₀, separation := γ / 8, scale := C }

/-- The guard needed by the fixed-radius real-well volume estimate at the left endpoint. -/
def RealWellMeasuredWindow.guardAtScale (W : RealWellMeasuredWindow) (ℓ r l α j θ : ℝ) : Prop :=
  let τ := W.scale * ℓ * r / (l * α * j ^ 3)
  let η := (1 / 2 : ℝ) / 2
  let v := min (1 / 2) (η / (16 * (W.derivativeBound + 1)))
  τ ≤ 1 ∧ W.shallowBound * τ ^ 2 ≤ η / 4 ∧
    θ ≤ W.hardBound / v ^ 5 * (W.fifthWidth * (r / (l * j)))

def RealWellMeasuredWindow.guard (W : RealWellMeasuredWindow) (r l α j θ : ℝ) : Prop :=
  W.guardAtScale 1 r l α j θ

def RealWellMeasuredWindow.denominatorHeightAtScale {h d : ℕ} (W : RealWellMeasuredWindow) (hd : 4 ≤ 2 * d)
    (two : Bool) (D : MvPolynomial (Fin (3 + h)) ℝ) (ℓ δ r l α j e ε : ℝ)
    (y : Fin 2 → ℝ) (z : SignedJointOutput h hd) : ℝ≥0∞ :=
  let amp := δ ^ 2 / 2 * (α ^ 2 * r ^ 4 * ℓ ^ 4)
  ENNReal.ofReal (j⁻¹ ^ 2 * amp) *
    mixedRealWellHeight hd two D j e W.hardBound l W.fifthBound
      (W.fifthWidth * (r / (l * j))) ((1 / 2 : ℝ) / 2) W.derivativeBound W.shallowBound
      W.centerBound W.heightBound W.transverseRadius (W.scale * ℓ * r / (l * α * j ^ 3))
      (W.thickness * ε) W.separation (retainedFlagWindow h hd r l W.flagBound W.retainedBound)
      (signedMixedOutput h hd ℓ (y, z))

def RealWellMeasuredWindow.denominatorHeight {h d : ℕ} (W : RealWellMeasuredWindow) (hd : 4 ≤ 2 * d)
    (two : Bool) (D : MvPolynomial (Fin (3 + h)) ℝ) (δ r l α j e ε : ℝ)
    (y : Fin 2 → ℝ) (z : SignedJointOutput h hd) : ℝ≥0∞ :=
  W.denominatorHeightAtScale hd two D 1 δ r l α j e ε y z

def RealWellMeasuredWindow.height {h d : ℕ} (W : RealWellMeasuredWindow) (hd : 4 ≤ 2 * d)
    (two : Bool) (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)) (δ r l α j e ε : ℝ)
    (y : Fin 2 → ℝ) (z : SignedJointOutput h hd) : ℝ≥0∞ :=
  W.denominatorHeight hd two (rationalDenominator d p U) δ r l α j e ε y z

def RealWellMeasuredWindow.budgetAtScale {h d : ℕ} (W : RealWellMeasuredWindow) (hd : 4 ≤ 2 * d)
    (two : Bool) (ℓ C δ r l α j θ : ℝ) : ℝ≥0∞ :=
  let τ := W.scale * ℓ * r / (l * α * j ^ 3)
  ENNReal.ofReal ((W.thickness / 2) ^ 2) *
    ENNReal.ofReal (realWindowCostCoefficient (h := h) hd two C δ W.flagBound W.retainedBound
      W.fifthBound W.hardBound ((1 / 2 : ℝ) / 2) W.fifthWidth θ W.derivativeBound W.shallowBound
      W.centerBound W.heightBound W.separation τ *
      ((r ^ (6 + 4 * h) * l ^ h / l ^ 3) * r ^ 32 * α ^ 17 * j ^ 11 * (ℓ / j) ^ 33 * W.scale ^ 13))

def RealWellMeasuredWindow.budget {h d : ℕ} (W : RealWellMeasuredWindow) (hd : 4 ≤ 2 * d)
    (two : Bool) (C δ r l α j θ : ℝ) : ℝ≥0∞ :=
  W.budgetAtScale (h := h) hd two 1 C δ r l α j θ

def RealWellMeasuredWindow.positive (W : RealWellMeasuredWindow) : Prop :=
  0 ≤ W.flagBound ∧ 0 ≤ W.retainedBound ∧ 0 ≤ W.fifthBound ∧ 0 < W.hardBound ∧ 0 < W.fifthWidth ∧
  0 ≤ W.derivativeBound ∧ 0 ≤ W.shallowBound ∧ 0 ≤ W.centerBound ∧ 0 ≤ W.heightBound ∧
  0 < W.separation ∧ 0 < W.scale ∧ 0 ≤ W.thickness

theorem sampledRealWellWindow_positive {κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M : ℝ}
    (hγ : 0 < γ) (hG : 0 < G) (hC₀ : 0 ≤ C₀) (hX : 0 ≤ X) (hD : 0 ≤ D)
    (hT₀ : 0 ≤ T₀) (hV₀ : 0 ≤ V₀) (hC : 0 < C) (hK : 0 ≤ K) (hB₀ : 0 ≤ B₀)
    (hC₁ : 0 < C₁) (hK₁ : 0 ≤ K₁) (ht : 0 < t) (hM : 0 ≤ M) (u N : ℕ) :
    (sampledRealWellWindow κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M u N).positive := by
  dsimp [RealWellMeasuredWindow.positive, sampledRealWellWindow, transverseWeightCost]
  repeat' apply And.intro
  all_goals first | assumption | positivity

/-- A single measurable majorant controls every disk-supported height of the same form. -/
theorem RealWellMeasuredWindow.majorant {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2 * d) (two : Bool) (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    {δ r l α j θ C : ℝ} (e sc hc : ℝ) (hδ : 0 < δ) (hr : 0 < r) (hl : 0 < l)
    (hα : 0 < α) (hj : 0 < j) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hC : 0 ≤ C)
    (hw : W.positive) (hguard : W.guard r l α j θ)
    (μ : Measure (Form ((3 + h) + 1) (2 * d))) [SFinite μ] {E : Set (Form ((3 + h) + 1) (2 * d))}
    (hE : MeasurableSet E) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    let obs := fun (F : Form ((3 + h) + 1) (2 * d)) (y : Fin 2 → ℝ) ↦
      rawSignedObservation hd p U F r δ j (α ^ 2) e sc hc 1 y
    (∀ y ∈ closedBall 0 W.centerBound, ∀ w : SignedJointOutput h hd → ℝ≥0∞, Measurable w →
      (∫⁻ F in E, w (obs F y) ∂μ) ≤ signedJointDensity C δ r j (α ^ 2) 1 * ∫⁻ z, w z) →
    ∃ B : Form ((3 + h) + 1) (2 * d) → ℝ≥0∞, Measurable B ∧
      (∀ F ∈ E, ∀ z, SelectedRealWindowDisk (closedBall 0 W.centerBound) ε
        (fun n y ↦ W.height hd two p U δ r l α j e (ε n) y (obs F y)) z → z ≤ B F) ∧
      (∫⁻ F, B F ∂μ) ≤ W.budget (h := h) hd two C δ r l α j θ := by
  intro obs hdensity
  let Z F := {z | F ∈ E ∧ SelectedRealWindowDisk (closedBall 0 W.centerBound) ε
    (fun n y ↦ W.height hd two p U δ r l α j e (ε n) y (obs F y)) z}
  obtain ⟨B, hm, hall, hb⟩ := measurable_majorant_of_all_selections μ Z
    (W.budget (h := h) hd two C δ r l α j θ) (by
      intro b hsel
      obtain ⟨hf, hkf, hb₀, hh, hχ, hD, hB, hP, hK, hs, hT, hξ⟩ := hw
      apply selected_real_window_shell μ hd two (rationalDenominator d p U) e W.transverseRadius
        hr hl hα hj zero_lt_one hC hδ hf hkf hb₀ hh (by norm_num) hχ hθ hθ₁ hD hB hP hK
        hs hT hξ hE measurableSet_closedBall _ (measurable_rawSignedObservation hd p U ..)
        hdensity ε hε b hguard.1 hguard.2.1 hguard.2.2
      exact hsel)
  exact ⟨B, hm, fun F hF z hz ↦ hall F z ⟨hF, hz⟩, hb⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
