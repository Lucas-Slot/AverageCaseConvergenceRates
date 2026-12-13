import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseSeventhTail
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexShallowTransverse

/-! The three entries of the transverse matrix and the Taylor errors in
its real positivity test. The full expansion through degree six keeps the
weak-axis sextic and the mixed term of degree five in the weak variable. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseAxisSix {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (y : α) :=
  vertexTransverseConstant c y+c 0 6*y^6

def transverseMixedSix {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (x y : α) :=
  ∑ i ∈ range 5, c (i+2) (4-i)*x^i*y^(4-i)

def transverseAxisQuadratic {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (y : α) := c 2 0+c 2 1*y+c 2 2*y^2
def transverseAxisDerivative {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (y : α) := c 3 0+c 3 1*y

theorem transverse_sextic_polynomial (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (x y : ℝ) :
    let c := vertexJetCoeff p
    ∑ k ∈ range 7, directionalCoeff p (realSlice ![x,y]) k =
      transverseAxisSix c y+x*(vertexTransverseLinear c y+c 1 5*y^5)+
      x^2*(transverseAxisQuadratic c y+transverseAxisDerivative c y*x+c 4 0*x^2+
        vertexTransverseFifth c x y+transverseMixedSix c x y) := by
  intro c
  rw [sum_range_succ (n := 6),vertex_transverse_taylor,directionalCoeff_vertexJets]
  simp only [c,vertexTransverseQuadratic,transverseAxisDerivative,transverseAxisQuadratic,
    transverseAxisSix,transverseMixedSix,sum_range_succ,sum_range_zero]
  dsimp only [vertexJetCoeff]
  norm_num
  ring

theorem transverse_sextic_coefficient (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {i j : ℕ} (h : i+j=6) :
    |vertexJetCoeff p i j| ≤ P.K/(P.L : ℝ)^2 := by
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  unfold vertexJetCoeff
  rw [h]
  exact (realBinaryRow_outer P hp 6 i).trans_eq (by field_simp <;> ring)

theorem transverse_mixed_six_bound {c : ℕ → ℕ → ℝ} {x y Y A : ℝ} (hY : 0 ≤ Y) (hx : |x| ≤ Y) (hy : |y| ≤ Y)
    (hA : 0 ≤ A) (ha : ∀ i j, i+j=6 → |c i j| ≤ A) : |transverseMixedSix c x y| ≤ 5*A*Y^4 := by
  apply (abs_sum_le_sum_abs ..).trans
  calc ∑ i ∈ range 5, |c (i+2) (4-i)*x^i*y^(4-i)| ≤ ∑ _i ∈ range 5, A*Y^4 := by
         apply sum_le_sum
         intro i hi
         have hi' := mem_range.mp hi
         rw [abs_mul,abs_mul,abs_pow,abs_pow,mul_assoc]
         apply mul_le_mul (ha _ _ (by omega)) _ (by positivity) hA
         have H := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx i) (pow_le_pow_left₀ (abs_nonneg _) hy (4-i))
           (by positivity) (pow_nonneg hY _)
         rwa [←pow_add,show i+(4-i)=4 by omega] at H
       _ = _ := by simp; ring

theorem transverse_seventh_ratio (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {Y D τ : ℝ} (hY : 0 < Y) (hYL : Y/(P.L : ℝ) ≤ 1/8)
    (hD : 1 ≤ D) (hτ : 0 < τ) (hr : 1/(P.L : ℝ)^2 ≤ D*τ^2) (ht : P.K/(P.L : ℝ)^2 ≤ D*τ^2) :
    ‖vertexSeventhRemainder p Y‖ ≤ 32768*D^2*Y^7*τ^3 := by
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have H := mul_le_mul ht (vertex_reciprocal_radius hD hτ.le hr) (by positivity : 0 ≤ 1/(P.L : ℝ))
    (mul_nonneg (zero_le_one.trans hD) (sq_nonneg τ))
  have HE : P.K/(P.L : ℝ)^3 ≤ D^2*τ^3 := by
    calc _ = (P.K/(P.L : ℝ)^2)*(1/(P.L : ℝ)) := by ring
         _ ≤ _ := H.trans_eq (by ring)
  exact (vertex_seventh_bound P hp hY hYL).trans (by
    nlinarith only [mul_le_mul_of_nonneg_right HE (by positivity : 0 ≤ 32768*Y^7)])

theorem transverse_matrix_envelope (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {Y D τ : ℝ} (hY : 1 ≤ Y) (hYL : Y/(P.L : ℝ) ≤ 1/8)
    (hD : 1 ≤ D) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hr : 1/(P.L : ℝ)^2 ≤ D*τ^2) (ht : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (h₅ : ∀ i j, i+j=5 → |vertexJetCoeff p i j| ≤ D*τ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ Y) :
    let c := vertexJetCoeff p
    0 ≤ transverseAxisSix c y+x*vertexTransverseLinear c y+
      x^2*(transverseAxisQuadratic c y+transverseAxisDerivative c y*x+c 4 0*x^2)+
      9*D*τ*Y^4*x^2+D*τ^2*Y^5*|x|+32768*D^2*Y^7*τ^3 := by
  intro c
  have hY₀ := zero_lt_one.trans_le hY
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hYL' : Y ≤ (P.L : ℝ) := by have H := (div_le_iff₀ hL).mp hYL; linarith only [H,hL]
  have hd := zero_lt_one.trans_le hD
  have h₆ (i j : ℕ) (hk : i+j=6) := (transverse_sextic_coefficient P hp hk).trans ht
  have hxy : ‖(![x,y] : Fin 2 → ℝ)‖ ≤ Y := by
    apply (pi_norm_le_iff_of_nonneg hY₀.le).mpr
    intro i; fin_cases i
    · exact hx.trans hY
    · exact hy
  let z : ℂ × ℂ := ((x : ℂ)/Y,(y : ℂ)/Y)
  have hz : ‖z‖ ≤ 1 := by
    apply max_le <;> change ‖(_ : ℂ)/Y‖ ≤ 1 <;> rw [norm_div,norm_real,Real.norm_eq_abs,norm_real,
      Real.norm_of_nonneg hY₀.le,div_le_one hY₀] <;> first | exact hy | exact hx.trans hY
  have hn := (Complex.nonneg_iff.mp (P.family.nonnegative ![x,y] (hxy.trans hYL'))).1
  change 0 ≤ (P.f (realSlice ![x,y])).re at hn
  rw [vertex_sextic_expansion P hp hY₀ hYL _ hxy,←ofReal_sum,transverse_sextic_polynomial,add_re,ofReal_re] at hn
  have hU := (le_abs_self (wienerEval (vertexSeventhRemainder p Y) z).re).trans ((abs_re_le_norm _).trans
    ((wienerEval_norm _ hz).trans (transverse_seventh_ratio P hp hY₀ hYL hD hτ hr ht)))
  have he₅ := (le_abs_self _).trans (vertex_transverse_fifth_bound c hY₀.le (hx.trans hY) hy
    (mul_nonneg hd.le hτ.le) (fun i hi ↦ h₅ _ _ (by omega)))
  have he₆ := (le_abs_self _).trans (transverse_mixed_six_bound hY₀.le (hx.trans hY) hy
    (mul_nonneg hd.le (sq_nonneg _)) h₆)
  have hτ₂ : τ^2 ≤ τ := by simpa only [sq,one_mul] using mul_le_mul_of_nonneg_right hτ₁ hτ.le
  have hE : vertexTransverseFifth c x y+transverseMixedSix c x y ≤ 9*D*τ*Y^4 := by
    nlinarith only [he₅,he₆,mul_le_mul_of_nonneg_right hτ₂ (by positivity : 0 ≤ D*Y^4),
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by decide : 3 ≤ 4)) (by positivity : 0 ≤ D*τ)]
  have hB : x*(c 1 5*y^5) ≤ D*τ^2*Y^5*|x| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_pow,mul_comm (|x|)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (h₆ 1 5 (by decide))
      (pow_le_pow_left₀ (abs_nonneg _) hy 5) (by positivity) (by positivity)) (abs_nonneg _)
  change 0 ≤ transverseAxisSix c y+x*(vertexTransverseLinear c y+c 1 5*y^5)+
    x^2*(transverseAxisQuadratic c y+transverseAxisDerivative c y*x+c 4 0*x^2+
      vertexTransverseFifth c x y+transverseMixedSix c x y)+(wienerEval (vertexSeventhRemainder p Y) z).re at hn
  linarith only [hn,hU,hB,mul_le_mul_of_nonneg_left hE (sq_nonneg x)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
