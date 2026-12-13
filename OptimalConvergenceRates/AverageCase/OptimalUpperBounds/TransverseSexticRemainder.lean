import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseMatrixWindows

/-! The complex errors in the retained sextic profile. The coefficient of
X² is of first order, the coefficient of X is of second order, and the
scalar Wiener tail is of third order in the analytic ratio. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseSquaredError (c : ℕ → ℕ → ℝ) (z : Fin 2 → ℂ) : ℂ :=
  let a := vertexComplexJet c
  vertexTransverseFifth a (z 0) (z 1)+transverseMixedSix a (z 0) (z 1)

def transverseLinearError (c : ℕ → ℕ → ℝ) (z : Fin 2 → ℂ) : ℂ := (c 1 5 : ℂ)*(z 1)^5

theorem transverse_squared_error_real (c : ℕ → ℕ → ℝ) (x : Fin 2 → ℝ) :
    transverseSquaredError c (realSlice x) =
      (vertexTransverseFifth c (x 0) (x 1)+transverseMixedSix c (x 0) (x 1) : ℝ) := by
  simp [transverseSquaredError,vertexTransverseFifth,transverseMixedSix,vertexComplexJet,realSlice]

theorem transverse_linear_error_real (c : ℕ → ℕ → ℝ) (x : Fin 2 → ℝ) :
    transverseLinearError c (realSlice x)=(c 1 5*(x 1)^5 : ℝ) := by simp [transverseLinearError,realSlice]

theorem transverse_sextic_profile_value (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L : ℝ) ≤ 1/8)
    (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ T) :
    let c := vertexJetCoeff p
    let z := realSlice x
    P.f z=((transverseAxisSix c (x 1) : ℝ) : ℂ)+z 0*(((vertexTransverseLinear c (x 1) : ℝ) : ℂ)+transverseLinearError c z)+
      (z 0)^2*(((vertexTransverseQuadratic c (x 0) (x 1) : ℝ) : ℂ)+transverseSquaredError c z)+
      transverseWienerValue (vertexSeventhRemainder p T) T z := by
  intro c z
  have he : ![x 0,x 1]=x := by funext i; fin_cases i <;> rfl
  have H := transverse_sextic_polynomial p (x 0) (x 1)
  rw [he] at H
  rw [vertex_sextic_expansion P hp hT hTL x hx,←ofReal_sum,H,transverse_linear_error_real,transverse_squared_error_real]
  dsimp only [c,z,realSlice,transverseWienerValue,vertexTransverseQuadratic,transverseAxisQuadratic,transverseAxisDerivative]
  push_cast
  ring

theorem transverse_sextic_error_bounds (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {r T D B τ : ℝ} (hrT : r < T) (hT : 1 ≤ T) (hTL : T/(P.L : ℝ) ≤ 1/8)
    (hD : 1 ≤ D) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hrad : 1/(P.L : ℝ)^2 ≤ D*τ^2) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hb : VertexShallowTransverseRows (vertexJetCoeff p) D B τ) (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) :
    let c := vertexJetCoeff p
    let U := transverseWienerValue (vertexSeventhRemainder p T) T
    (AnalyticAt ℂ (transverseSquaredError c) z ∧ ‖transverseSquaredError c z‖ ≤ 9*D*T^4*τ) ∧
    (AnalyticAt ℂ (transverseLinearError c) z ∧ ‖transverseLinearError c z‖ ≤ D*T^5*τ^2) ∧
    (AnalyticAt ℂ U z ∧ ‖U z‖ ≤ 32768*D^2*T^7*τ^3) := by
  intro c U
  have hd := zero_lt_one.trans_le hD
  have ht := zero_lt_one.trans_le hT
  have hx := ((norm_le_pi_norm z 0).trans hz).trans hrT.le
  have hy := ((norm_le_pi_norm z 1).trans hz).trans hrT.le
  have hproj (i : Fin 2) : AnalyticAt ℂ (fun u : Fin 2 → ℂ ↦ u i) z :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  have h₀ := hproj 0
  have h₁ := hproj 1
  have h₆ (i j : ℕ) (h : i+j=6) := (transverse_sextic_coefficient P hp h).trans htail
  have hA (i j : ℕ) : ‖vertexComplexJet c i j‖=|c i j| := by simp [vertexComplexJet]
  have hW := transverse_wiener_disk (vertexSeventhRemainder p T) ht
  refine ⟨⟨?_,?_⟩,⟨analyticAt_const.mul (h₁.pow 5),?_⟩,hW.2.1 z (hz.trans_lt hrT),
    (hW.1 z (hz.trans hrT.le)).trans (transverse_seventh_ratio P hp ht hTL hD hτ hrad htail)⟩
  · change AnalyticAt ℂ (fun x : Fin 2 → ℂ ↦ vertexTransverseFifth (vertexComplexJet c) (x 0) (x 1)+
      transverseMixedSix (vertexComplexJet c) (x 0) (x 1)) z
    dsimp only [vertexTransverseFifth,transverseMixedSix,sum_range_succ,sum_range_zero]
    repeat' first | assumption | exact analyticAt_const | apply AnalyticAt.add | apply AnalyticAt.mul | apply AnalyticAt.pow
  · have H₅ := transverse_complex_fifth_bound (c := vertexComplexJet c) ht.le hx hy (mul_nonneg hd.le hτ.le)
      (fun i hi ↦ (hA _ _).le.trans (hb.fifth_row _ _ (by omega)))
    have H₆ := transverse_complex_mixed_bound (k := 4) (fun i ↦ vertexComplexJet c (i+2) (4-i)) ht.le hx hy
      (mul_nonneg hd.le (sq_nonneg τ)) (fun i hi ↦ (hA _ _).le.trans (h₆ _ _ (by omega)))
    apply (norm_add_le ..).trans
    change ‖vertexTransverseFifth (vertexComplexJet c) (z 0) (z 1)‖+‖transverseMixedSix (vertexComplexJet c) (z 0) (z 1)‖ ≤ _
    change ‖transverseMixedSix (vertexComplexJet c) (z 0) (z 1)‖ ≤ (4+1 : ℝ)*(D*τ^2)*T^4 at H₆
    have Hτ : τ^2 ≤ τ := by simpa only [sq,one_mul] using mul_le_mul_of_nonneg_right hτ₁ hτ.le
    nlinarith only [H₅,H₆,mul_le_mul_of_nonneg_left Hτ (by positivity : 0 ≤ D*T^4),
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by decide : 3 ≤ 4)) (mul_nonneg hd.le hτ.le)]
  · change ‖(c 1 5 : ℂ)*(z 1)^5‖ ≤ _
    rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (h₆ 1 5 (by decide)) (pow_le_pow_left₀ (norm_nonneg _) hy 5) (by positivity) (by positivity)).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
