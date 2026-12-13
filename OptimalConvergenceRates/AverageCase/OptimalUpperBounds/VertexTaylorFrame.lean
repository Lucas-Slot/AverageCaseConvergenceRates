import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPhysicalTaylor

/-! The two-variable Taylor expansion in a vertex frame. The error splits into a
sixth-order series and a multiple of the transverse coordinate. The latter includes
the mixed quintic and the two terms eliminated by the vertex and angular equations. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexPureValue (c : ℕ → ℕ → ℝ) (x : ℝ) :=
  c 0 0+c 1 0*x+c 2 0*x^2+c 3 0*x^3+c 4 0*x^4

def vertexWeakValue (c : ℕ → ℕ → ℝ) (y : ℝ) :=
  c 0 1*y+c 0 2*y^2+c 0 3*y^3+c 0 4*y^4+c 0 5*y^5

def vertexRawCore (c : ℕ → ℕ → ℝ) (x y : ℝ) :=
  vertexPureValue c x+x*y*(c 1 1+c 2 1*x+c 3 1*x^2)+c 2 2*x^2*y^2

def vertexMixedValue (c : ℕ → ℕ → ℝ) (x y : ℝ) :=
  c 1 2*y^2+c 1 3*y^3+∑ i ∈ range 5, c (i+1) (4-i)*x^i*y^(4-i)

theorem vertex_taylor_polynomial (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (x y : ℝ) :
    let c := vertexJetCoeff p
    ∑ k ∈ range 6, directionalCoeff p (realSlice ![x,y]) k =
      vertexRawCore c x y+vertexWeakValue c y+x*vertexMixedValue c x y := by
  intro c
  simp only [directionalCoeff_vertexJets,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
    vertexRawCore,vertexPureValue,vertexWeakValue,vertexMixedValue,c,vertexJetCoeff,sum_range_succ,sum_range_zero]
  norm_num
  ring

def vertexMixedSeries (c : ℕ → ℕ → ℝ) (T : ℝ) : BidiskWiener :=
  (T^2*c 1 2) • seriesMonomial (0,2)+(T^3*c 1 3) • seriesMonomial (0,3)+
    ∑ i ∈ range 5, (T^4*c (i+1) (4-i)) • seriesMonomial (i,4-i)

theorem vertexMixedSeries_value (c : ℕ → ℕ → ℝ) {T : ℝ} (hT : 0 < T) (x y : ℝ)
    (hz : ‖((x : ℂ)/T,(y : ℂ)/T)‖ ≤ 1) :
    wienerEval (vertexMixedSeries c T) ((x : ℂ)/T,(y : ℂ)/T) = ((vertexMixedValue c x y : ℝ) : ℂ) := by
  rw [← wienerCharacter_eval _ hz]
  simp only [vertexMixedSeries,vertexMixedValue,sum_range_succ,sum_range_zero,map_add,map_smul,
    wienerCharacter,coefficientSeriesLift_monomial,bidiskMonomial,Complex.real_smul]
  norm_num
  push_cast
  field_simp [show (T : ℂ) ≠ 0 by exact_mod_cast hT.ne'] <;> ring

theorem vertexMixedSeries_bound (c : ℕ → ℕ → ℝ) {T B : ℝ} (hT : 1 ≤ T)
    (h₂ : |c 1 2| ≤ B) (h₃ : |c 1 3| ≤ B) (h₅ : ∀ i < 5, |c (i+1) (4-i)| ≤ B) :
    ‖vertexMixedSeries c T‖ ≤ 7*T^4*B := by
  have ht := zero_le_one.trans hT
  have hh (k : ℕ) (hk : k ≤ 4) (v : ℝ) (hv : |v| ≤ B) (ij : ℕ × ℕ) :
      ‖(T^k*v) • seriesMonomial ij‖ ≤ T^4*B := by
    rw [norm_smul,norm_seriesMonomial,mul_one,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg ht]
    exact mul_le_mul (pow_le_pow_right₀ hT hk) hv (abs_nonneg _) (by positivity)
  have hsum : ‖∑ i ∈ range 5, (T^4*c (i+1) (4-i)) • seriesMonomial (i,4-i)‖ ≤ 5*(T^4*B) := by
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _i ∈ range 5, T^4*B := sum_le_sum fun i hi ↦ hh 4 le_rfl _ (h₅ _ (mem_range.mp hi)) _
         _ = _ := by simp
  unfold vertexMixedSeries
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add (hh 2 (by decide) _ h₂ _) (hh 3 (by decide) _ h₃ _))) hsum).trans_eq
  ring

theorem vertex_frame_expansion (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8)
    (x y : ℝ) (hx : |x| ≤ T) (hy : |y| ≤ T) :
    let c := vertexJetCoeff p
    let z : ℂ × ℂ := ((x : ℂ)/T,(y : ℂ)/T)
    P.f (realSlice ![x,y]) = ((vertexRawCore c x y + vertexWeakValue c y : ℝ) : ℂ) +
      wienerEval (vertexSixthRemainder p T) z + (x : ℂ)*wienerEval (vertexMixedSeries c T) z := by
  intro c z
  have hv : ‖(![x,y] : Fin 2 → ℝ)‖ ≤ T := by
    apply (pi_norm_le_iff_of_nonneg hT.le).mpr
    intro i
    fin_cases i <;> simpa only [Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Real.norm_eq_abs] using ‹_›
  have hz : ‖z‖ ≤ 1 := by
    apply max_le <;> change ‖(_ : ℂ)/T‖ ≤ 1 <;> rw [norm_div,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hT.le,div_le_one hT,Real.norm_eq_abs] <;> assumption
  have H := vertex_physical_expansion P hp hT hTL ![x,y] hv
  rw [← Complex.ofReal_sum,vertex_taylor_polynomial] at H
  rw [H,vertexMixedSeries_value c hT _ _ hz]
  dsimp only [z,c,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  push_cast
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
