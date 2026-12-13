import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTransverseBudget

/-! Eliminating the Wiener norms in the transverse stopping test. The rectangular
scale gains one power against the weak quadratic, and the higher-order
longitudinal coefficients lose at most twelve powers of the enlarged radius. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexDepthConstant (D : ℝ) :=
  let C := vertexAxisConstant D
  D^2+10*D^3+C+3*(2*C^2*D+1024*D+(28*D)^2)

theorem VertexDepthData.quartic_bounds {P : TaylorParent 2} {v : VertexTestFrame P} {t τ B D : ℝ}
    (h : VertexDepthData v t τ B D) :
    |v.quartic (0,0)| ≤ D^2*(v.γ*B) ∧ (v.quartic (1,0))^2 ≤ 10*D^3*(v.γ*B) := by
  have hd := zero_le_one.trans h.one_le
  have ha := v.amplitude_pos
  have hg := v.scale_pos
  have hB := (abs_nonneg _).trans h.quadratic
  have hg₂ : v.γ^2 ≤ v.γ := by rw [sq]; exact mul_le_of_le_one_right hg.le h.scale_le
  have hg₄ : (v.γ^2)^2 ≤ v.γ :=
    (pow_le_pow_left₀ (sq_nonneg _) hg₂ 2).trans hg₂
  have hs : |v.shift| ≤ D :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 4*|v.slope|)).trans h.translation
  have hs₂ : v.shift^2 ≤ D^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have ht := mul_le_mul (pow_le_pow_left₀ ha.le h.amplitude 2) h.normal (sq_nonneg _) (sq_nonneg _)
  have hn := mul_le_mul h.neck hs₂ (sq_nonneg _) (mul_nonneg hd hB)
  have hj : (v.a*v.coeff 1 0-2*v.neck*v.shift)^2 ≤ 10*D^3*B := by
    nlinarith only [sq_nonneg (v.a*v.coeff 1 0+2*v.neck*v.shift), ht, hn]
  constructor
  · have he : v.quartic (0,0) = v.γ^2*(v.a*v.coeff 0 0) := shearedHorizontalSeries_coeff _ _ _ 0 (by decide)
    rw [he,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos ha]
    exact (mul_le_mul hg₂ (mul_le_mul h.amplitude h.height (abs_nonneg _) hd) (by positivity) hg.le).trans_eq (by ring)
  · have he : v.quartic (1,0) = v.γ^2*(v.a*v.coeff 1 0-2*v.neck*v.shift) := shearedHorizontalSeries_coeff _ _ _ 1 (by decide)
    rw [he,mul_pow]
    exact (mul_le_mul hg₄ hj (sq_nonneg _) hg.le).trans_eq (by ring)

theorem VertexDepthData.pencil_budget {P : TaylorParent 2} {v : VertexTestFrame P} {t τ B D : ℝ}
    (h : VertexDepthData v t τ B D) :
    let Q := vertexHighMass v.coeff t
    |v.quartic (0,0)|+(v.quartic (1,0))^2+‖wienerVertical v.transverse‖+‖v.transverse‖^2 ≤
      vertexDepthConstant D*(v.γ*B+v.T^12*Q) := by
  intro Q
  let C := vertexAxisConstant D
  let X := v.γ*B
  let Y := v.T^6*Q
  let Z := v.T^12*Q
  let A := C*(X+Y)
  let L := 32*v.γ*|v.neck|
  let J := 28*D*v.T^4*τ
  have hd := zero_le_one.trans h.one_le
  have hg := v.scale_pos
  have hB := (abs_nonneg _).trans h.quadratic
  have hT : 1 ≤ v.T := (by norm_num : (1 : ℝ) ≤ 4).trans v.radius_le
  have hT₀ := zero_le_one.trans hT
  have ht := (sq_nonneg _).trans h.ratio
  have hτ := (abs_nonneg _).trans h.mixed_cubic
  have htQ : t ≤ Q := le_add_of_nonneg_left (by positivity)
  have hQ := ht.trans htQ
  have hC : 0 ≤ C := by dsimp [C,vertexAxisConstant]; positivity
  have hX : 0 ≤ X := mul_nonneg hg.le hB
  have hZ : 0 ≤ Z := mul_nonneg (pow_nonneg hT₀ _) hQ
  have hY : 0 ≤ Y := mul_nonneg (pow_nonneg hT₀ _) hQ
  have hXZ : X ≤ X+Z := le_add_of_nonneg_right hZ
  have hZ' : Z ≤ X+Z := le_add_of_nonneg_left hX
  have hYZ : Y ≤ Z := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by decide : 6 ≤ 12)) hQ
  have hX₂ : X^2 ≤ D*X := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hB h.scale_le).trans h.budget_le) hX
  have hY₂ : Y^2 ≤ D*Z := by
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.high_le hQ) (pow_nonneg hT₀ 12) using 1 <;>
      dsimp [Y,Z] <;> ring
  have hA₂ : A^2 ≤ 2*C^2*D*(X+Z) := by
    have H : (X+Y)^2 ≤ 2*D*(X+Z) := by nlinarith only [sq_nonneg (X-Y),hX₂,hY₂]
    convert mul_le_mul_of_nonneg_left H (sq_nonneg C) using 1 <;> (try dsimp [A]) <;> ring
  have hL₂ : L^2 ≤ 1024*D*(X+Z) := by
    have hγ₂ : v.γ^2 ≤ v.γ := by rw [sq]; exact mul_le_of_le_one_right hg.le h.scale_le
    have hh := mul_le_mul hγ₂ h.neck (sq_nonneg _) hg.le
    apply le_trans _ (mul_le_mul_of_nonneg_left hXZ (by positivity : 0 ≤ 1024*D))
    dsimp only [L,X]
    rw [mul_pow,mul_pow,sq_abs]
    nlinarith only [hh]
  have hJ₂ : J^2 ≤ (28*D)^2*(X+Z) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hZ' (sq_nonneg _))
    have hh := mul_le_mul (pow_le_pow_right₀ hT (by decide : 8 ≤ 12)) (h.ratio.trans htQ)
      (sq_nonneg τ) (pow_nonneg hT₀ 12)
    convert mul_le_mul_of_nonneg_left hh (sq_nonneg (28*D)) using 1 <;> (try dsimp [J,Z]) <;> ring
  obtain ⟨hax,hbulk⟩ := h.error_bounds
  change ‖wienerVertical v.transverse‖ ≤ A at hax
  change ‖v.transverse‖ ≤ A+L+J at hbulk
  have hs : (A+L+J)^2 ≤ 3*(A^2+L^2+J^2) := by
    nlinarith only [sq_nonneg (A-L),sq_nonneg (A-J),sq_nonneg (L-J)]
  have he := (pow_le_pow_left₀ (norm_nonneg _) hbulk 2).trans (hs.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hA₂ hL₂) hJ₂) (by norm_num : (0 : ℝ) ≤ 3)))
  obtain ⟨h₀,h₁⟩ := h.quartic_bounds
  have hh₀ := h₀.trans (mul_le_mul_of_nonneg_left hXZ (sq_nonneg D))
  have hh₁ := h₁.trans (mul_le_mul_of_nonneg_left hXZ (by positivity : 0 ≤ 10*D^3))
  have hhA := hax.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hYZ) hC)
  apply (add_le_add (add_le_add (add_le_add hh₀ hh₁) hhA) he).trans_eq
  change _ = (D^2+10*D^3+C+3*(2*C^2*D+1024*D+(28*D)^2))*(X+Z)
  ring

theorem vertex_parent_depth_inequality {P : TaylorParent 2} {v : VertexTestFrame P} {t τ B D : ℝ}
    (h : VertexDepthData v t τ B D) (N : ℕ) {r : ℝ}
    (hr : v.covers r (1/16)) (hδ : v.a*v.coeff 0 2 ≤ 1/2) (hR : ‖v.quartic‖ ≤ 1/4096) :
    chartCertificate P.f r (v.unscale*(3/4)^(N+3)) (v.unscale*(384*9^(N+4))) (8*(N+5)+1) ∨
      v.a*|v.coeff 0 2| ≤ 2^40*(N+2 : ℝ)^2*vertexDepthConstant D*
        (v.γ*B+v.T^12*vertexHighMass v.coeff t) := by
  rcases vertex_parent_transverse v N hr hδ hR with H|H
  · exact Or.inl H
  right
  rw [abs_mul,abs_of_pos v.amplitude_pos] at H
  exact (H.trans (mul_le_mul_of_nonneg_left h.pencil_budget (by positivity))).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
