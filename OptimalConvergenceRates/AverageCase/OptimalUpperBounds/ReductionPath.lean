import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LiftSquareFactors

/-! A path records the actual stationary reductions, their scales, and the
small derivatives at the terminal residual. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure StoppingInput (n : ℕ) where
  f : (Fin n → ℂ) → ℂ
  L : NNReal
  K : ℝ
  r : ℝ
  threshold_pos : 0 < r
  threshold_le : r ≤ (L:ℝ)/2
  radius_le : (L:ℝ) ≤ 1
  bound_nonneg : 0 ≤ K
  family : StoppingFamily n f L K

theorem StoppingInput.radius_pos {n : ℕ} (P : StoppingInput n) : 0 < P.L := by
  change 0 < (P.L:ℝ)
  linarith [P.threshold_pos,P.threshold_le]

def HasStoppedJets {n : ℕ} (P : StoppingInput n) (A : ℝ) : Prop :=
  ∃ p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ, HasFPowerSeriesAt P.f p 0 ∧
    ∀ (i : Fin 4) (v : Fin n → ℝ), ‖v‖ ≤ 1 →
      |directionalCoeff p (realSlice v) i| ≤ (A*P.r)^(4-i.val)

structure ReductionLink {n : ℕ} (P : StoppingInput (n+1)) (T : StoppingInput n) where
  S : ℝ
  R : ℝ
  ρ : ℝ
  M : ℝ
  a : ℝ
  rotation : RealRotation (n+1)
  reduction : StationaryReduction P.f S R ρ M a rotation
  threshold_le : P.r ≤ S
  scale_le : S ≤ (P.L:ℝ)/8
  inner_le : ρ ≤ R
  outer_le : R ≤ 1/4
  child_radius : (T.L:ℝ) = S*(ρ/2)
  child_function : T.f = physicalResidual reduction.residual S
  child_bound : T.K = M/(ρ/2)^4
  child_threshold : T.r = (ρ/4)*P.r

def ReductionLink.controlled {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) (c B : ℝ) : Prop :=
  c ≤ l.ρ ∧ c ≤ l.a ∧ l.M ≤ B

inductive ReachesStoppedResidual (c B : ℝ) :
    {n k : ℕ} → StoppingInput n → StoppingInput k → Prop
  | stop {n} (P : StoppingInput n) (hn : 2 ≤ n) (hjet : HasStoppedJets P B) :
      ReachesStoppedResidual c B P P
  | step {n k} {P : StoppingInput (n+1)} {U : StoppingInput n} {T : StoppingInput k}
      (l : ReductionLink P U) (hc : l.controlled c B) (tail : ReachesStoppedResidual c B U T) :
      ReachesStoppedResidual c B P T

theorem ReachesStoppedResidual.weaken {n k : ℕ} {P : StoppingInput n} {T : StoppingInput k}
    {c B d A : ℝ} (H : ReachesStoppedResidual c B P T) (hc : d ≤ c) (hB : B ≤ A) (h₀ : 0 ≤ B) :
    ReachesStoppedResidual d A P T := by
  induction H with
  | stop P hn hj =>
    obtain ⟨p,hp,hj⟩ := hj
    exact .stop P hn ⟨p,hp,fun i v hv ↦ (hj i v hv).trans (pow_le_pow_left₀
      (mul_nonneg h₀ P.threshold_pos.le) (mul_le_mul_of_nonneg_right hB P.threshold_pos.le) _)⟩
  | step l hl _ ih =>
    exact .step l ⟨hc.trans hl.1,hc.trans hl.2.1,hl.2.2.trans hB⟩ ih

theorem ReachesStoppedResidual.terminal {n k : ℕ} {P : StoppingInput n} {T : StoppingInput k}
    {c B : ℝ} (H : ReachesStoppedResidual c B P T) :
    2 ≤ k ∧ k ≤ n ∧ T.r ≤ P.r ∧ HasStoppedJets T B := by
  induction H with
  | stop P hn hj => exact ⟨hn,le_rfl,le_rfl,hj⟩
  | @step n k P U T l _ _ ih =>
    have h : U.r ≤ P.r := by
      rw [l.child_threshold]
      apply mul_le_of_le_one_left P.threshold_pos.le
      linarith [l.inner_le,l.outer_le]
    exact ⟨ih.1,by omega,ih.2.2.1.trans h,ih.2.2.2⟩

theorem ReachesStoppedResidual.last_split {n k : ℕ} {P : StoppingInput n} {T : StoppingInput k}
    {c B : ℝ} (H : ReachesStoppedResidual c B P T) :
    (n = k ∧ HEq P T) ∨ ∃ (U : StoppingInput (k+1)) (l : ReductionLink U T), l.controlled c B := by
  induction H with
  | stop => exact Or.inl ⟨rfl,HEq.rfl⟩
  | @step n k P U T l hl _ ih =>
    rcases ih with ⟨rfl,he⟩ | last
    · obtain rfl := eq_of_heq he
      exact Or.inr ⟨P,l,hl⟩
    · exact Or.inr last

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
