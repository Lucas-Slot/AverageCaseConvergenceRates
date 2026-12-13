import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRootColumns
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RegularQuarticScale

/-! Division of the full Wiener series with a quantitative bound expressed
directly in the four roots of the monic quartic. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem root_conditioned_division {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ[X]) (z : Fin 4 → ℂ), q.natDegree=4 → Squarefree q →
      Function.Injective z → (∀ i, ‖z i‖ ≤ R) → q.map Complex.ofRealHom=Lagrange.nodal univ z →
      ∃ U V : BidiskWiener →L[ℝ] BidiskWiener, ‖U‖ ≤ C*(1+quarticRootCost z) ∧
        ‖V‖ ≤ C*(1+quarticRootCost z) ∧ ∀ F, wienerMul (homogeneousGradient 4 q).1 (U F)+
          wienerMul (homogeneousGradient 4 q).2 (V F)+wienerLow F=F := by
  obtain ⟨C,hC,H⟩ := quartic_root_columns hR
  refine ⟨3*C,by positivity,?_⟩
  intro q z hq hs hinj hroot he
  let B := C*(1+quarticRootCost z)
  have hB : 0 ≤ B := mul_nonneg hC.le (by linarith [quarticRootCost_nonneg z])
  obtain ⟨J,hJ⟩ := squarefree_quintic_division q hq hs
  let t (i : Fin 6) : degreeLT ℝ 6 := ⟨monomial i.val 1,mem_degreeLT.mpr (by simp [degree_monomial,i.isLt])⟩
  let u (i : Fin 6) := (J (t i)).2.val
  let v (i : Fin 6) := (J (t i)).1.val
  have hdeg (w : degreeLT ℝ 3) : w.val.natDegree ≤ 2 := by
    by_cases hw : w.val=0
    · simp [hw]
    · have h := (natDegree_lt_iff_degree_lt hw).mpr (mem_degreeLT.mp w.property)
      omega
  have hcol (i : Fin 6) : q.derivative*u i+transverseQuarticDerivative q*v i=monomial i.val 1 := hJ (t i)
  have hcoeff (i : Fin 6) (j : ℕ) : ‖(u i).coeff j‖ ≤ B ∧ ‖(v i).coeff j‖ ≤ B := by
    have H' := H z hinj hroot i ((u i).map Complex.ofRealHom) ((v i).map Complex.ofRealHom)
      (natDegree_map_le.trans (hdeg _)) (natDegree_map_le.trans (hdeg _))
    have hc := congrArg (Polynomial.map Complex.ofRealHom) (hcol i)
    simp only [transverseQuarticDerivative,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_C,Polynomial.map_X,Polynomial.map_monomial,← Polynomial.derivative_map,he] at hc
    have h₁ := H' (by simpa [← X_pow_eq_monomial] using hc) j
    simpa [B,coeff_map] using h₁
  let U (i : Fin 6) := homogeneousWiener 2 (u i)
  let V (i : Fin 6) := homogeneousWiener 2 (v i)
  have hU (i : Fin 6) : ‖U i‖ ≤ 3*B := by simpa only [U,Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using (homogeneousWiener_estimate 2 _ (hdeg _) hB (fun j ↦ (hcoeff i j).1)).1
  have hV (i : Fin 6) : ‖V i‖ ≤ 3*B := by simpa only [V,Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using (homogeneousWiener_estimate 2 _ (hdeg _) hB (fun j ↦ (hcoeff i j).2)).1
  have hcol' (i : Fin 6) : wienerMul (homogeneousWiener 3 q.derivative) (U i) +
      wienerMul (homogeneousWiener 3 (transverseQuarticDerivative q)) (V i) = seriesMonomial (i.val,5-i.val) := by
    dsimp only [U,V]
    rw [homogeneousWiener_mul _ _ _ _ (by rw [natDegree_derivative,hq]) (hdeg _),
      homogeneousWiener_mul _ _ _ _ (transverseQuarticDerivative_degree hq.le) (hdeg _),← map_add,hcol,
      homogeneousWiener_monomial,one_smul]
  obtain ⟨u',v',hu',hv',h'⟩ := wiener_gradient_division U V (by positivity : 0 ≤ 3*B) hU hV hcol'
  refine ⟨u',v',by simpa [B,mul_assoc] using hu',by simpa [B,mul_assoc] using hv',?_⟩
  simpa only [homogeneousGradient_quartic q hq.le] using h'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
