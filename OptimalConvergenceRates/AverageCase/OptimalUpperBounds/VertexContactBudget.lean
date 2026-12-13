import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexParentTests

/-! Failure of the vertex tests in the original coefficients. The mixed quintic
is charged quadratically, while pure longitudinal coefficients enter linearly. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexWeakMass (c : ℕ → ℕ → ℝ) (t : ℝ) :=
  |c 0 1|+|c 0 3|+|c 0 5|+max |c 0 2| t

def VertexTestFrame.contactConstant {P : TaylorParent 2} (v : VertexTestFrame P) :=
  5000*(1+v.γ^2*v.a)*v.T^6

theorem vertex_contact_budget {P : TaylorParent 2} (v : VertexTestFrame P) {t τ M : ℝ}
    (h₄ : |v.coeff 0 4| ≤ t) (h₆ : 2*P.K/(P.L : ℝ)^2 ≤ t) (hτ : τ^2 ≤ t)
    (h₂ : |v.coeff 1 2| ≤ τ) (h₃ : |v.coeff 1 3| ≤ τ)
    (h₅ : ∀ i < 5, |v.coeff (i+1) (4-i)| ≤ τ) (hM : vertexWeakMass v.coeff t ≤ M) :
    let A := v.contactConstant
    let m := vertexWeakMass v.coeff t
    ‖wienerVertical v.contact‖+‖v.contact‖^2 ≤ A*(1+2*A*(M+1))*m := by
  intro A m
  let c := v.coeff
  let W := |c 0 1| *v.T+(|c 0 3|+|c 0 4|+|c 0 5|)*v.T^5
  let b := v.γ^2*v.a
  have hb : 0 ≤ b := mul_nonneg (sq_nonneg _) v.amplitude_pos.le
  have hT : 1 ≤ v.T := (by norm_num : (1 : ℝ) ≤ 4).trans v.radius_le
  have ht := (abs_nonneg _).trans h₄
  have hmτ := (abs_nonneg _).trans h₂
  have hm : 0 ≤ m := by dsimp [m,vertexWeakMass]; positivity
  have hAm : 0 ≤ A := by change 0 ≤ 5000*(1+b)*v.T^6; positivity
  have H (k : ℕ) (hk : k ≤ 6) : v.T^k ≤ v.T^6 := pow_le_pow_right₀ hT hk
  have htm : t ≤ m := (le_max_right ..).trans (le_add_of_nonneg_left (by positivity))
  have hcm : |c 0 2| ≤ m := (le_max_left ..).trans (le_add_of_nonneg_left (by positivity))
  have hW : W ≤ m*v.T^6 := by
    have H₁ : v.T ≤ v.T^6 := by simpa using H 1 (by decide)
    have hsum : |c 0 1|+|c 0 3|+|c 0 4|+|c 0 5| ≤ m := by
      change _ ≤ |c 0 1|+|c 0 3|+|c 0 5|+max |c 0 2| t
      linarith only [h₄,le_max_right |c 0 2| t]
    apply le_trans _ (mul_le_mul_of_nonneg_right hsum (by positivity))
    dsimp only [W]
    apply (add_le_add (mul_le_mul_of_nonneg_left H₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (H 5 (by decide)) (by positivity))).trans_eq
    ring
  have hC := mul_le_mul hcm (H 2 (by decide)) (sq_nonneg _) hm
  have hU : ‖v.sixth‖ ≤ 4096*m*v.T^6 := by
    apply (vertexSixthRemainder_bound P v.analytic (zero_lt_one.trans_le hT) v.parent_le).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    convert mul_le_mul_of_nonneg_left (h₆.trans htm) (by norm_num : (0 : ℝ) ≤ 4096) using 1 <;> ring
  have hV : ‖v.mixed‖ ≤ 7*v.T^6*τ := by
    apply (vertexMixedSeries_bound _ hT h₂ h₃ h₅).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (H 4 (by decide)) (by norm_num)) hmτ
  obtain ⟨haxis,hbulk,_,_⟩ := vertex_sheared_error_bounds v.amplitude_pos.le v.scale_pos v.radius_le
    v.coeff v.sixth v.mixed v.rectangle_le
  change ‖wienerVertical v.contact‖ ≤ b*(W+|c 0 2| *v.T^2+‖v.sixth‖) at haxis
  change ‖v.contact‖ ≤ b*(W+|c 0 2| *v.T^2+‖v.sixth‖)+4*v.γ^2*v.a*‖v.mixed‖ at hbulk
  have hfirst : b*(W+|c 0 2| *v.T^2+‖v.sixth‖) ≤ A*m := by
    have hsum : W+|c 0 2| *v.T^2+‖v.sixth‖ ≤ 4098*(m*v.T^6) := by linarith only [hW,hC,hU]
    apply (mul_le_mul_of_nonneg_left hsum hb).trans
    change _ ≤ 5000*(1+b)*v.T^6*m
    nlinarith only [mul_nonneg hm (pow_nonneg (zero_le_one.trans hT) 6),
      mul_nonneg hb (mul_nonneg hm (pow_nonneg (zero_le_one.trans hT) 6))]
  have hsecond : 4*v.γ^2*v.a*‖v.mixed‖ ≤ A*τ := by
    rw [show 4*v.γ^2*v.a=4*b by dsimp [b]; ring]
    apply (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 4*b)).trans
    change _ ≤ 5000*(1+b)*v.T^6*τ
    nlinarith only [mul_nonneg hmτ (pow_nonneg (zero_le_one.trans hT) 6),
      mul_nonneg hb (mul_nonneg hmτ (pow_nonneg (zero_le_one.trans hT) 6))]
  have hB := hbulk.trans (add_le_add hfirst hsecond)
  have he : (A*m+A*τ)^2 ≤ 2*A^2*((M+1)*m) := by
    have hh : (m+τ)^2 ≤ 2*((M+1)*m) := by
      nlinarith only [sq_nonneg (m-τ),mul_le_mul_of_nonneg_right hM hm,hτ,htm]
    convert mul_le_mul_of_nonneg_left hh (sq_nonneg A) using 1 <;> ring
  exact (add_le_add (haxis.trans hfirst) ((pow_le_pow_left₀ (norm_nonneg _) hB 2).trans he)).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
