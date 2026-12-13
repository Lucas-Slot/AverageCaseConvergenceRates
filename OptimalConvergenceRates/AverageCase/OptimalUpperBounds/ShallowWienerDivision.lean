import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowQuinticColumns
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DirectionalWienerDivision

/-! Division in the full bidisk algebra for one shallow real direction.
The inverse loses six powers of ellipticity. The inverse depth occurs
only on the restriction of the input to that line. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem shallow_wiener_division {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m a b c η : ℝ}, 0 < η → η ≤ 1 → η ≤ a → 4*η^2 ≤ 4*a*c-b^2 →
      |a| ≤ K → |b| ≤ K → |c| ≤ K → 0 < m → m ≤ 1 → 2220*K^4*m ≤ η^5 →
      let g := homogeneousGradient 4 (shallowQuartic m a b c)
      ∃ U V : BidiskWiener →L[ℝ] BidiskWiener, ∀ F,
        wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F ∧
        ‖U F‖ ≤ C/η^6*(‖F‖+m⁻¹*‖wienerLine F‖) ∧ ‖V F‖ ≤ C/η^6*(‖F‖+m⁻¹*‖wienerLine F‖) ∧
        ‖wienerLine (V F)‖ ≤ C/η^6*‖F‖ := by
  let N := (Fintype.card (Equiv.Perm (Fin 5)):ℝ)*(4*K)^5
  let C₀ := 3*(1+4*K)*(N+1)
  have hK' := zero_le_one.trans hK
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hC : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀,hC,?_⟩
  intro m a b c η hη hη₁ ha hell ha' hb hc hm hm' hsmall g
  let Q := shallowQuartic m a b c
  let D := (1+4*K/η)*(N/η^5+1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨u,v,s,t,hdeg,hs,ht,hb₁,hb₂,hcol⟩ := shallow_quintic_columns hK hη ha hell ha' hb hc hm hm' hsmall
  have hQ : Q.natDegree ≤ 4 := by
    dsimp [Q,shallowQuartic]
    apply (natDegree_add_le ..).trans (max_le _ (by simp))
    apply (natDegree_add_le ..).trans (max_le _ (by apply (natDegree_mul_le ..).trans; simp))
    apply (natDegree_add_le ..).trans (max_le _ _) <;> apply (natDegree_mul_le ..).trans <;> simp
  have H (p : ℝ[X]) (hd : p.natDegree ≤ 2) (hcoeff : ∀ j, |p.coeff j| ≤ D) :
      ‖homogeneousWiener 2 p‖ ≤ 3*D := by
    simpa only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using (homogeneousWiener_estimate 2 p hd hD hcoeff).1
  have he (p w : ℝ[X]) (i : Fin 6) :
      homogeneousWiener 2 (p+(if i.val=5 then Polynomial.C m⁻¹*w else 0)) =
      homogeneousWiener 2 p+(if i.val=5 then m⁻¹ • homogeneousWiener 2 w else 0) := by
    split_ifs <;> simp [← smul_eq_C_mul]
  have hdeg' (p w : ℝ[X]) (i : Fin 6) (hp : p.natDegree ≤ 2) (hw : w.natDegree ≤ 2) :
      (p+(if i.val=5 then Polynomial.C m⁻¹*w else 0)).natDegree ≤ 2 := by
    split_ifs
    · exact (natDegree_add_le ..).trans (max_le hp ((natDegree_C_mul_le ..).trans hw))
    · simpa using hp
  have hT : wienerLine (homogeneousWiener 2 t)=0 := by
    simp [wienerLine_homogeneous t (ht.trans (by decide : 1 ≤ 2)),coeff_eq_zero_of_natDegree_lt (show t.natDegree<2 by omega)]
  have hcol' (i : Fin 6) :
      wienerMul g.1 (homogeneousWiener 2 (u i)+(if i.val=5 then m⁻¹ • homogeneousWiener 2 s else 0))+
      wienerMul g.2 (homogeneousWiener 2 (v i)+(if i.val=5 then m⁻¹ • homogeneousWiener 2 t else 0))=
        seriesMonomial (i.val,5-i.val) := by
    change wienerMul (homogeneousGradient 4 Q).1 _ + wienerMul (homogeneousGradient 4 Q).2 _ = _
    rw [homogeneousGradient_quartic Q hQ,← he,← he]
    rw [homogeneousWiener_mul _ _ _ _ ((natDegree_derivative_le ..).trans (by omega))
        (hdeg' _ _ _ ((hdeg i).1.trans (by decide)) hs),
      homogeneousWiener_mul _ _ _ _ (transverseQuarticDerivative_degree hQ)
        (hdeg' _ _ _ (hdeg i).2 (ht.trans (by decide))),← map_add,hcol, X_pow_eq_monomial,homogeneousWiener_monomial,one_smul]
  obtain ⟨U,V,H'⟩ := directional_wiener_division g.1 g.2 _ _ _ _ (inv_nonneg.mpr hm.le) (by positivity : 0 ≤ 3*D)
    (fun i ↦ H _ ((hdeg i).1.trans (by decide)) (fun j ↦ (hb₁ i j).1))
    (fun i ↦ H _ (hdeg i).2 (fun j ↦ (hb₁ i j).2)) (H s hs (fun j ↦ (hb₂ j).1))
    (H t (ht.trans (by decide)) (fun j ↦ (hb₂ j).2)) hT hcol'
  have hcost : 3*D ≤ C₀/η^6 := by
    apply (le_div_iff₀ (pow_pos hη _)).mpr
    calc 3*D*η^6 = 3*(η+4*K)*(N+η^5) := by dsimp [D]; field_simp <;> ring
         _ ≤ C₀ := by
           dsimp only [C₀]
           exact mul_le_mul (by linarith) (add_le_add le_rfl (pow_le_one₀ hη.le hη₁)) (by positivity) (by positivity)
  refine ⟨U,V,fun F ↦ ?_⟩
  obtain ⟨he,h₁,h₂,h₃⟩ := H' F
  have hs' : 0 ≤ ‖F‖+m⁻¹*‖wienerLine F‖ := by positivity
  exact ⟨he,h₁.trans (mul_le_mul_of_nonneg_right hcost hs'),h₂.trans (mul_le_mul_of_nonneg_right hcost hs'),
    h₃.trans (mul_le_mul_of_nonneg_right hcost (norm_nonneg _))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
