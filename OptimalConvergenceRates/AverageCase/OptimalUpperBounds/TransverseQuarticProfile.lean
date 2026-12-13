import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseHeightTest
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexQuarticProfile

/-! The retained matrix pencil of an ordinary horizontal quartic.
Its derivative quotient and both affine coefficients are explicit in
the true Taylor coefficients and the weak quadratic depth. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def horizontalQuartic (R : BidiskWiener) : ℝ[X] :=
  ∑ j ∈ range 5, monomial j (R (j,0))

theorem horizontalQuartic_degree (R : BidiskWiener) : (horizontalQuartic R).natDegree ≤ 4 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by have := mem_range.mp hj; omega)

theorem horizontalQuartic_real (R : BidiskWiener) (x y : ℝ) (hz : ‖((x : ℂ),(y : ℂ))‖ ≤ 1) :
    wienerEval (vertexCutoff 4 R) (x,y) = (((horizontalQuartic R).eval x : ℝ) : ℂ) := by
  rw [← wienerCharacter_eval _ hz,vertexCutoff_finite,map_sum]
  have hm (j : ℕ) : wienerCharacter ((x : ℂ),(y : ℂ)) hz (seriesMonomial (j,0)) = (x : ℂ)^j := by
    simp [wienerCharacter,bidiskMonomial]
  simp [horizontalQuartic,eval_finsetSum,map_smul,hm,Complex.real_smul,eval_monomial,Finset.sum_range_succ]

def transverseQuarticData (t : ℝ) (R E : BidiskWiener) (G : WienerPair) : TransversePencilData where
  t := t
  c₀ := R (1,0)/2-t^2*(3*R (3,0)/2)
  c₁ := R (2,0)-t^2*(2*R (4,0))
  D := (3*R (3,0)/2) • seriesMonomial (0,0) + (2*R (4,0)) • seriesMonomial (1,0)
  C := vertexCutoff 4 R
  E := E
  Ex := G.1
  Ey := G.2

theorem transverseQuartic_gradient (t : ℝ) (R E : BidiskWiener) (G : WienerPair) :
    (transverseQuarticData t R E G).HasCoreGradient := by
  have H := ((wiener_monomial_gradient (2,2) 1).add_series
    (wiener_monomial_gradient (0,2) (t^2))).add_series (vertex_quartic_gradient R)
  unfold TransversePencilData.HasCoreGradient
  convert H using 1
  · simp [TransversePencilData.core,transverseQuarticData]
  · apply Prod.ext <;> simp [transverseQuarticData,transverseHorizontalColumn,transverseVerticalColumn,
      vertexCutoffDerivative_finite,sum_range_succ,monomialGradient,Prod.mk_add_mk,smul_smul,
      smul_add,Prod.fst_add,Prod.snd_add] <;> module

theorem transverseQuartic_small {t : ℝ} (ht : 0 < t) (ht₂ : t^2 ≤ 1/2) (R E : BidiskWiener) (G : WienerPair)
    (hR : ‖R‖ ≤ 1/4096) (h₀ : |R (0,0)| ≤ t^2/4096) (h₁ : |R (1,0)| ≤ t/4096) :
    let d := transverseQuarticData t R E G
    ‖d.D‖ ≤ 1 ∧ |d.c₀| ≤ (1/1024)*t ∧ |d.c₁| ≤ 1/1024 ∧
    ∀ x : ℝ, |x| ≤ 1/4 → |(horizontalQuartic R).eval x| ≤ (x^2+t^2)/128 := by
  intro d
  have hh (j : ℕ) : |R (j,0)| ≤ 1/4096 := (lp.norm_apply_le_norm one_ne_zero R (j,0)).trans hR
  have ht' : t ≤ 1 := by nlinarith only [ht₂,sq_nonneg (t-1)]
  have hsq : t^2 ≤ t := by rw [sq]; exact mul_le_of_le_one_right ht.le ht'
  refine ⟨?_,?_,?_,?_⟩
  · change ‖(3*R (3,0)/2) • _+(2*R (4,0)) • _‖ ≤ _
    apply (norm_add_le ..).trans
    simp only [norm_smul,norm_seriesMonomial,mul_one,Real.norm_eq_abs,abs_div,abs_mul]
    norm_num
    linarith only [hh 3,hh 4]
  · rw [← Real.norm_eq_abs]
    dsimp only [d,transverseQuarticData]
    apply (norm_sub_le ..).trans
    simp only [Real.norm_eq_abs]
    simp only [abs_div,abs_mul,abs_pow,abs_of_pos ht]
    norm_num
    nlinarith only [h₁,mul_le_mul_of_nonneg_left (hh 3) (sq_nonneg t),hsq]
  · rw [← Real.norm_eq_abs]
    dsimp only [d,transverseQuarticData]
    apply (norm_sub_le ..).trans
    simp only [Real.norm_eq_abs]
    simp only [abs_mul,abs_pow,abs_of_pos ht]
    norm_num
    nlinarith only [hh 2,mul_le_mul_of_nonneg_left (hh 4) (sq_nonneg t),ht₂]
  · intro x hx
    have hx' := hx.trans (by norm_num : (1 : ℝ)/4 ≤ 1)
    have hpow (j : ℕ) (hj : 2 ≤ j) : |x|^j ≤ x^2 :=
      (pow_le_pow_of_le_one (abs_nonneg x) hx' hj).trans_eq (sq_abs x)
    have H (j : ℕ) (hj : 2 ≤ j) : |R (j,0)*x^j| ≤ (1/4096)*x^2 := by
      rw [abs_mul,abs_pow]
      exact mul_le_mul (hh _) (hpow j hj) (pow_nonneg (abs_nonneg x) _) (by norm_num)
    have H₁ : |R (1,0)*x| ≤ (t/4096)*|x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg x)
    simp only [horizontalQuartic,eval_finsetSum,sum_range_succ,sum_range_zero,zero_add,eval_monomial,
      eval_add,pow_zero,pow_one,mul_one]
    calc
      _ ≤ |R (0,0)|+|R (1,0)*x|+|R (2,0)*x^2|+|R (3,0)*x^3|+|R (4,0)*x^4| := by
        grw [abs_add_le,abs_add_le,abs_add_le,abs_add_le]
      _ ≤ _ := by
        nlinarith only [H₁,h₀,H 2 (by decide),H 3 (by decide),H 4 (by decide),
          sq_nonneg (t-|x|),sq_abs x,sq_nonneg t,sq_nonneg x]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
