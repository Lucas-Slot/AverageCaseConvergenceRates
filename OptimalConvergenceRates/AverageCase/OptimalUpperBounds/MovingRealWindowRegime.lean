import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowSelection

/-! The depth regime expressed in the normalized directions used for observation. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

/-- Select the corresponding branch of the quartic tests in the common-center depth lemma. -/
def MovingRealVertex.regime {f : Plane → ℝ} {two : Bool} {e : Fin 2 → Plane} {c w X D T : ℝ}
    (V : MovingRealVertex f two e c w X D T) (hw : w ≤ 1) (η γ ε₁ ε₂ : ℝ) : Prop :=
  let v := V.direction hw
  if two then γ ≤ |vertexDet (v 0).axis (v 1).axis| ∧ |(v 0).depth| + |(v 1).depth| ≤ ε₂
  else |(v 0).depth| ≤ ε₁ ∧ η ≤ (v 0).coeff 2 2 ∧
    4 * η ^ 2 ≤ 4 * (v 0).coeff 2 2 * (v 0).coeff 4 0 - ((v 0).coeff 3 1) ^ 2

theorem MovingRealVertex.regime_depth {f : Plane → ℝ} {two : Bool} {e : Fin 2 → Plane}
    {c w X D T η γ ε₁ ε₂ : ℝ} (V : MovingRealVertex f two e c w X D T) {hw : w ≤ 1}
    (h : V.regime hw η γ ε₁ ε₂) : VertexRealWellRegime (V.direction hw) η γ ε₁ ε₂ := by
  cases two
  · exact Or.inl h
  · exact Or.inr h

private theorem det_swap_abs (u v : Plane) : |vertexDet u v| = |vertexDet v u| := by
  rw [show vertexDet u v = -vertexDet v u by unfold vertexDet; ring, abs_neg]

private theorem det_normalized {f : Plane → ℝ} {x : Plane} {c : ℝ}
    (u v : VertexWellDirection f x c) :
    |vertexDet u.axis v.axis| ≤ 4 * |vertexDet (wellAxis u.e u.s) (wellAxis v.e v.s)| := by
  let a (z : VertexWellDirection f x c) := Real.sqrt (1 + z.s ^ 2)
  have hpos (z : VertexWellDirection f x c) : 0 < a z := Real.sqrt_pos.mpr (by positivity)
  have hle (z : VertexWellDirection f x c) : a z ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    have hh := abs_le.mp z.slope_bound
    constructor
    · norm_num
    · nlinarith only [mul_nonneg (by linarith only [hh.2] : 0 ≤ 1 - z.s)
        (by linarith only [hh.1] : 0 ≤ 1 + z.s)]
  have he (z : VertexWellDirection f x c) : z.axis = a z • wellAxis z.e z.s := by
    change vertexWellAxis z.e z.s = a z • (a z)⁻¹ • vertexWellAxis z.e z.s
    rw [smul_smul, mul_inv_cancel₀ (hpos z).ne', one_smul]
  rw [he u, he v]
  have hid (p q : Plane) (A B : ℝ) : vertexDet (A • p) (B • q) = A * B * vertexDet p q := by
    simp [vertexDet, smul_eq_mul]
    ring
  rw [hid, abs_mul, abs_mul, abs_of_pos (hpos u), abs_of_pos (hpos v)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (mul_le_mul (hle u) (hle v) (hpos v).le (by norm_num)).trans_eq (by norm_num)

theorem MovingRealVertex.regime_separation {f : Plane → ℝ} {two : Bool} {e : Fin 2 → Plane}
    {c w X D T η γ ε₁ ε₂ : ℝ} (V : MovingRealVertex f two e c w X D T) {hw : w ≤ 1}
    (hγ : 0 < γ) (h : V.regime hw η γ ε₁ ε₂) (i : Fin 2) (htwo : two = true) :
    γ / 8 < |vertexDet (movingRealAxis f (e i) c w V.point)
      (movingRealAxis f (e (Fin.rev i)) c w V.point)| := by
  subst two
  have hh : γ ≤ |vertexDet (V.direction hw 0).axis (V.direction hw 1).axis| := h.1
  have hn := hh.trans (det_normalized (V.direction hw 0) (V.direction hw 1))
  have hl : γ / 8 < |vertexDet (movingRealAxis f (e 0) c w V.point)
      (movingRealAxis f (e 1) c w V.point)| := by
    change γ ≤ 4 * |vertexDet (movingRealAxis f (e 0) c w V.point)
      (movingRealAxis f (e 1) c w V.point)| at hn
    linarith
  fin_cases i
  · exact hl
  · exact (det_swap_abs _ _) ▸ hl

theorem ShallowOutputWindows.mono_derivative {q : BinaryJetBlocks} {u g : Plane} {B τ D D' : ℝ}
    (hw : ShallowOutputWindows q g u D B τ) (hD : D ≤ D') :
    ShallowOutputWindows q g u D' B τ := by
  obtain ⟨h₀, h₁, h₂⟩ := (transverse_hessian_window_iff ..).mp hw.quadratic
  exact { hw with quartic_bound := hw.quartic_bound.trans hD
                  quadratic := (transverse_hessian_window_iff ..).mpr ⟨h₀.trans hD, h₁, h₂⟩ }

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
