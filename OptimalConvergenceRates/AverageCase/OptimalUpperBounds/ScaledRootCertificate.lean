import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RootRegularCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReductionTransport

/-! The root test for a quartic with arbitrary positive leading coefficient.
The inverse carries the reciprocal of that coefficient. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem homogeneousGradient_const_mul (a : ℝ) (q : ℝ[X]) (hq : q.natDegree ≤ 4) :
    homogeneousGradient 4 (C a*q)=a • homogeneousGradient 4 q := by
  rw [homogeneousGradient_quartic _ ((natDegree_C_mul_le ..).trans hq),homogeneousGradient_quartic _ hq]
  have h₁ : (C a*q).derivative = a • q.derivative := by simp [smul_eq_C_mul]
  have h₂ : transverseQuarticDerivative (C a*q) = a • transverseQuarticDerivative q := by
    simp [transverseQuarticDerivative,smul_eq_C_mul,derivative_mul]; ring
  simp [h₁,h₂]

theorem scaled_root_division {R : ℝ} (hR : 1 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (q : ℝ[X]) {a : ℝ}, 0 < a → ∀ z : Fin 4 → ℂ,
      Function.Injective z → (∀ i, ‖z i‖ ≤ R) →
      q.map Complex.ofRealHom=C (a:ℂ)*Lagrange.nodal univ z →
      ∃ U V : BidiskWiener →L[ℝ] BidiskWiener,
        ‖U‖ ≤ a⁻¹*(C₀*(1+quarticRootCost z)) ∧ ‖V‖ ≤ a⁻¹*(C₀*(1+quarticRootCost z)) ∧
        ∀ F, wienerMul (homogeneousGradient 4 q).1 (U F)+wienerMul (homogeneousGradient 4 q).2 (V F)+wienerLow F=F := by
  obtain ⟨C₀,hC,H⟩ := root_conditioned_division hR
  refine ⟨C₀,hC,?_⟩
  intro q a ha z hinj hz hq
  let p := C a⁻¹*q
  have he : p.map Complex.ofRealHom=Lagrange.nodal univ z := by
    simp only [p,Polynomial.map_mul,map_C,hq,← mul_assoc,← map_mul]
    change C (((a⁻¹:ℝ):ℂ)*(a:ℂ))*_= _
    rw [Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast ha.ne'),map_one,one_mul]
  have hp : q=C a*p := by simp [p,← mul_assoc,← map_mul,ha.ne']
  obtain ⟨hd,hsep⟩ := quartic_of_distinct_roots p z hinj he
  obtain ⟨U,V,hU,hV,hdiv⟩ := H p z hd hsep hinj hz he
  refine ⟨a⁻¹ • U,a⁻¹ • V,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr ha.le)
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr ha.le)
  · intro F
    rw [hp,homogeneousGradient_const_mul a p hd.le]
    simpa [map_smul,ContinuousLinearMap.smul_apply,smul_smul,ha.ne'] using hdiv F

theorem scaled_root_certificate {K D R : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hR : 1 ≤ R) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧
      ∀ (P : StoppingInput 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ),
        P.K ≤ K → HasFPowerSeriesAt P.f p 0 →
        ∀ {B h a : ℝ}, 0 ≤ B → 0 < h → h ≤ 1 → B/P.L ≤ η^2*h^2 →
        (∀ (i : Fin 4) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) i| ≤ B^(4-i.val)) →
        (∀ x : Fin 2 → ℝ, h*‖x‖^4 ≤ directionalCoeff p (realSlice x) 4) → 0 < a →
        ∀ z : Fin 4 → ℂ, Function.Injective z → (∀ i, ‖z i‖ ≤ R) →
        (realBinaryRow p 4).map Complex.ofRealHom=C (a:ℂ)*Lagrange.nodal univ z →
        a⁻¹*(1+quarticRootCost z)*h ≤ D →
        ∃ m ≤ 6, LocalSquareFactors P.f ((η*h*P.L)/4) 0 ((η*h*P.L)^4*(1296*(K+1))) m := by
  obtain ⟨C₀,hC,H⟩ := scaled_root_division hR
  obtain ⟨η,hη,hη₁,H'⟩ := regular_quartic_scale hK (mul_nonneg hC.le hD)
  refine ⟨η,hη,hη₁,?_⟩
  intro P p hPK hp B h a hB hh hh₁ hBL hj hf ha z hinj hz hq hcost
  obtain ⟨U,V,hU,hV,hdiv⟩ := H _ ha z hinj hz hq
  have hpos : 0 < 1+quarticRootCost z := by linarith [quarticRootCost_nonneg z]
  apply H' P p hPK hp hB hh hh₁ hBL hj hf (by positivity : 0 < a⁻¹*(C₀*(1+quarticRootCost z))) _ U V hU hV hdiv
  calc _ = C₀*(a⁻¹*(1+quarticRootCost z)*h) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hcost hC.le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
