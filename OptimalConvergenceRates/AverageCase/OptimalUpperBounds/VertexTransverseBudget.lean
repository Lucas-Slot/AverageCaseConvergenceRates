import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexContactBudget

/-! Scale-dependent bounds for the matrix test. The axis costs the rectangular
scale times the weak quadratic budget, plus the higher longitudinal terms.
The full error has two additional terms from the mixed quadratic and quintic. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexHighMass (c : ℕ → ℕ → ℝ) (t : ℝ) := |c 0 3|+|c 0 4|+|c 0 5|+t
def vertexAxisConstant (D : ℝ) := D^3+D*(D^2+8*D)+4097*D

structure VertexDepthData {P : TaylorParent 2} (v : VertexTestFrame P) (t τ B D : ℝ) : Prop where
  one_le : 1 ≤ D
  scale_le : v.γ ≤ 1
  width : v.γ*v.T ≤ D
  amplitude : v.a ≤ D
  translation : |v.shift|+4*|v.slope| ≤ D
  quadratic : |v.coeff 0 2| ≤ B
  budget_le : B ≤ D
  high_le : vertexHighMass v.coeff t ≤ D
  linear : |v.coeff 0 1| ≤ D*B
  height : |v.coeff 0 0| ≤ D*B
  normal : (v.coeff 1 0)^2 ≤ D*B
  neck : v.neck^2 ≤ D*B
  parent : 2*P.K/(P.L : ℝ)^2 ≤ t
  ratio : τ^2 ≤ t
  mixed_cubic : |v.coeff 1 2| ≤ τ
  mixed_quartic : |v.coeff 1 3| ≤ τ
  mixed_fifth : ∀ i < 5, |v.coeff (i+1) (4-i)| ≤ τ

theorem VertexDepthData.error_bounds {P : TaylorParent 2} {v : VertexTestFrame P} {t τ B D : ℝ}
    (h : VertexDepthData v t τ B D) :
    let Q := vertexHighMass v.coeff t
    let H := vertexAxisConstant D*(v.γ*B+v.T^6*Q)
    ‖wienerVertical v.transverse‖ ≤ H ∧ ‖v.transverse‖ ≤ H+32*v.γ*|v.neck|+28*D*v.T^4*τ := by
  intro Q H
  let c := v.coeff
  let S := |v.shift|+4*|v.slope|
  let F := |c 0 3|+|c 0 4|+|c 0 5|
  let W := |c 0 1| *v.T+F*v.T^5
  let b := v.γ^2*v.a
  have ha := v.amplitude_pos
  have hg := v.scale_pos
  have hd := zero_le_one.trans h.one_le
  have hB := (abs_nonneg _).trans h.quadratic
  have ht := (sq_nonneg _).trans h.ratio
  have hτ := (abs_nonneg _).trans h.mixed_cubic
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hQ : 0 ≤ Q := by change 0 ≤ F+t; positivity
  have hFQ : F ≤ Q := le_add_of_nonneg_right ht
  have htQ : t ≤ Q := le_add_of_nonneg_left hF
  have hT : 1 ≤ v.T := (by norm_num : (1 : ℝ) ≤ 4).trans v.radius_le
  have hT₀ := zero_le_one.trans hT
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hg₂ : v.γ^2 ≤ v.γ := by rw [sq]; exact mul_le_of_le_one_right hg.le h.scale_le
  have hbD : b ≤ D := (mul_le_of_le_one_left ha.le (hg₂.trans h.scale_le)).trans h.amplitude
  have hlow : b*(|c 0 1| *v.T) ≤ D^3*(v.γ*B) := by
    calc _ = v.γ*(v.γ*v.T)*v.a*|c 0 1| := by dsimp [b]; ring
         _ ≤ v.γ*D*D*(D*B) := by
           exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h.width hg.le) h.amplitude ha.le
             (by positivity)) h.linear (abs_nonneg _) (by positivity)
         _ = _ := by ring
  have hU : ‖v.sixth‖ ≤ 4096*Q*v.T^6 := by
    apply (vertexSixthRemainder_bound P v.analytic (zero_lt_one.trans_le hT) v.parent_le).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    convert mul_le_mul_of_nonneg_left (h.parent.trans htQ) (by norm_num : (0 : ℝ) ≤ 4096) using 1 <;> ring
  have hhigh : b*(F*v.T^5+‖v.sixth‖) ≤ 4097*D*(v.T^6*Q) := by
    have H₁ := mul_le_mul hFQ (pow_le_pow_right₀ hT (by decide : 5 ≤ 6)) (by positivity) hQ
    have H₂ := mul_le_mul hbD (add_le_add H₁ hU) (by positivity) hd
    exact H₂.trans_eq (by ring)
  have hc : |v.a*c 0 2| ≤ D*B := by
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_mul h.amplitude h.quadratic (abs_nonneg _) hd
  have hcross : |v.a*c 0 2| *(v.γ^2*S^2+8*v.γ*S) ≤ D*(D^2+8*D)*(v.γ*B) := by
    have H₁ := mul_le_mul hg₂ (pow_le_pow_left₀ hS h.translation 2) (sq_nonneg _) hg.le
    have H₂ := mul_le_mul_of_nonneg_left h.translation (by positivity : 0 ≤ 8*v.γ)
    exact (mul_le_mul hc (add_le_add H₁ H₂) (by positivity) (by positivity)).trans_eq (by ring)
  have H' : b*(W+‖v.sixth‖)+|v.a*c 0 2| *(v.γ^2*S^2+8*v.γ*S) ≤ H := by
    have he : b*(W+‖v.sixth‖) = b*(|c 0 1| *v.T)+b*(F*v.T^5+‖v.sixth‖) := by dsimp [W]; ring
    rw [he]
    apply (add_le_add (add_le_add hlow hhigh) hcross).trans
    dsimp only [H,vertexAxisConstant]
    nlinarith only [mul_nonneg (show 0 ≤ 4097*D by positivity) (mul_nonneg hg.le hB),
      mul_nonneg (show 0 ≤ D^3+D*(D^2+8*D) by positivity) (mul_nonneg (pow_nonneg hT₀ 6) hQ)]
  have hV := vertexMixedSeries_bound _ hT h.mixed_cubic h.mixed_quartic h.mixed_fifth
  have hmix : 4*v.γ^2*v.a*‖v.mixed‖ ≤ 28*D*v.T^4*τ := by
    rw [show 4*v.γ^2*v.a=4*b by dsimp [b]; ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hbD (by norm_num : (0 : ℝ) ≤ 4)) hV (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  obtain ⟨_,_,hax,hbulk⟩ := vertex_sheared_error_bounds ha.le hg v.radius_le v.coeff v.sixth v.mixed v.rectangle_le
  exact ⟨hax.trans H',hbulk.trans (add_le_add (add_le_add H' le_rfl) hmix)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
