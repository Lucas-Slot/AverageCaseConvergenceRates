import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalQuarticCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticGradientColumns

/-! Exact local squares on a Taylor parent near a fixed regular elliptic quartic. -/

noncomputable section
open Set Metric Complex Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem quartic_gradient_perturbation {q q₀ : ℝ[X]} (hq : q.natDegree ≤ 4)
    (h₀ : q₀.natDegree ≤ 4) {ε : ℝ} (hε : 0 ≤ ε) (hc : ∀ i, ‖(q-q₀).coeff i‖ ≤ ε) :
    ‖homogeneousGradient 4 q - homogeneousGradient 4 q₀‖ ≤ 20*ε := by
  let E := q-q₀
  have hd : E.natDegree ≤ 4 := (natDegree_sub_le ..).trans (max_le hq h₀)
  have he : homogeneousGradient 4 E = homogeneousGradient 4 q - homogeneousGradient 4 q₀ := by
    rw [homogeneousGradient_quartic _ hd,homogeneousGradient_quartic _ hq,
      homogeneousGradient_quartic _ h₀]
    have htr : transverseQuarticDerivative E = transverseQuarticDerivative q -
        transverseQuarticDerivative q₀ := by
      simp only [E,transverseQuarticDerivative,map_sub,mul_sub]
      abel
    rw [htr,show E.derivative = q.derivative-q₀.derivative from map_sub _ _ _,map_sub,map_sub]
    rfl
  rw [← he]
  simpa only [Nat.cast_ofNat,show ((4:ℝ)+1)*4 = 20 by norm_num] using
    (homogeneousWiener_estimate 4 E hd hε hc).2

set_option maxHeartbeats 1200000 in
-- Elaboration identifies the physical model with its value and gradient in the Wiener algebra.
theorem TaylorParent.regular_quartic_neighborhood (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    {T h M a b C : ℝ} (hT : 0 < T) (hTL : T / (P.L : ℝ) ≤ 1 / 8) (hh : h ≤ 1)
    (hM : 0 ≤ M) (hQ : ∀ x : Fin 2 → ℝ,
      h*‖x‖^4 ≤ directionalCoeff p (realSlice x) 4 ∧ directionalCoeff p (realSlice x) 4 ≤ M*‖x‖^4)
    (ha : ‖smallTaylorPart p T‖ ≤ a) (hb : ‖tailTaylorPart p T‖ ≤ b)
    {g : WienerPair} (U V : BidiskWiener →L[ℝ] BidiskWiener) (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C)
    (hdiv : ∀ F, wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F)
    (h₁ : 8*C*(a+‖homogeneousGradient 4 (realBinaryRow p 4)-g‖+b) ≤ 1)
    (h₂ : 2*C*b ≤ 1/256) (h₃ : 256*(a+2*b) ≤ h) :
    ∃ m ≤ 6, LocalSquareFactors P.f (T/4) 0 (T^4*(1296*(M+1))) m := by
  let A := smallTaylorPart p T
  let H := tailTaylorPart p T
  let W := principalWienerRow p
  let Q := wienerQuartic W
  let g' := homogeneousGradient 4 (realBinaryRow p 4)
  let E := g'-g+A.2
  obtain ⟨hS,_⟩ := tailTaylorPart_estimate P hp hT hTL
  have ha₁ := (le_max_left .. : ‖A.1‖ ≤ ‖A‖).trans ha
  have ha₂ := (le_max_right .. : ‖A.2‖ ≤ ‖A‖).trans ha
  have hb₁ := (le_max_left .. : ‖H.1‖ ≤ ‖H‖).trans hb
  have hb₂ := (le_max_right .. : ‖H.2‖ ≤ ‖H‖).trans hb
  have hQ' (x : Fin 2 → ℝ) : h*‖x‖^4 ≤ MvPolynomial.eval x Q ∧
      MvPolynomial.eval x Q ≤ M*‖x‖^4 := by
    rw [show MvPolynomial.eval x Q = directionalCoeff p (realSlice x) 4 from fourthTaylorRow_eval p x]
    exact hQ x
  have hg := perturbedQuarticValue_gradient (homogeneousWiener_low le_rfl _ (binaryRow_degree _))
    (smallTaylorPart_low p T) (homogeneousWiener_gradient 4 (realBinaryRow p 4))
    (smallTaylorPart_gradient p T)
  have he : g+E = g'+A.2 := by dsimp [E]; abel
  have hE : ‖E‖ ≤ a+‖g'-g‖ := by linarith only [norm_add_le (g'-g) A.2,ha₂]
  have hgrad : HasWienerGradient (perturbedQuarticValue Q A.1) (g+E) := by rw [he]; exact hg
  obtain ⟨m,hm,hs⟩ := wiener_square_certificate hC hU hV hdiv
    ((mul_le_mul_of_nonneg_left (add_le_add hE hb₂) (by positivity)).trans h₁)
    ((mul_le_mul_of_nonneg_left hb₁ (by positivity)).trans h₂) Q A.1 (wienerQuartic_degree W)
    hM hQ' (by linarith only [ha₁,hb₁,h₃]) hgrad (tailTaylorPart_gradient p T hS)
    (physicalWienerModel_nonnegative P hp hT hTL)
  have hf : LocalSquareFactors (fun z : Fin 2 → ℂ ↦ physicalWienerModel p T (z 0,z 1))
      (1/4) 0 (1296*(M+1)) m := hs.mono le_rfl (by linarith only [ha₁,hb₁,h₃,hh])
  have hc := hf.rescale_quartic (f := P.f) hT
    (fun x hx ↦ physicalWienerModel_value P hp hT hTL x (hx.trans (by norm_num)))
  exact ⟨m,hm,by simpa only [div_eq_mul_inv,one_mul] using hc⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
