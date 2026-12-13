import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseQuadraticFloor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTaylorFrame

/-! The retained transverse quadratic and the two axial polynomials at the
shallow well. The physical sixth-order remainder and the true quintic give
a uniform lower bound for the quadratic on a fixed inner disk. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexTransverseQuadratic {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (x y : α) :=
  c 2 0+c 3 0*x+c 2 1*y+c 4 0*x^2+c 3 1*x*y+c 2 2*y^2

def vertexTransverseLinear {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (y : α) := ∑ j ∈ range 5, c 1 j*y^j
def vertexTransverseConstant {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (y : α) := ∑ j ∈ range 6, c 0 j*y^j
def vertexTransverseFifth {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (x y : α) := ∑ i ∈ range 4, c (i+2) (3-i)*x^i*y^(3-i)

theorem vertex_transverse_taylor (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (x y : ℝ) :
    let c := vertexJetCoeff p
    ∑ k ∈ range 6, directionalCoeff p (realSlice ![x,y]) k =
      x^2*(vertexTransverseQuadratic c x y+vertexTransverseFifth c x y)+x*vertexTransverseLinear c y+
        vertexTransverseConstant c y := by
  intro c
  rw [vertex_taylor_polynomial]
  simp only [vertexRawCore,vertexPureValue,vertexWeakValue,vertexMixedValue,vertexTransverseQuadratic,
    vertexTransverseFifth,vertexTransverseLinear,vertexTransverseConstant,sum_range_succ,sum_range_zero]
  dsimp only [c]
  norm_num
  ring

theorem vertex_transverse_constant_bound (c : ℕ → ℕ → ℝ) {y T K : ℝ} (hT : 1 ≤ T) (hy : |y| ≤ T)
    (hK : 0 ≤ K) (h : ∀ i ≤ 5, |c 0 i| ≤ K) : |vertexTransverseConstant c y| ≤ 6*K*T^5 := by
  apply (abs_sum_le_sum_abs ..).trans
  calc ∑ j ∈ range 6, |c 0 j*y^j| ≤ ∑ _j ∈ range 6, K*T^5 := by
         apply sum_le_sum
         intro j hj
         have hj' := mem_range.mp hj
         rw [abs_mul,abs_pow]
         exact mul_le_mul (h j (by omega)) ((pow_le_pow_left₀ (abs_nonneg _) hy j).trans
           (pow_le_pow_right₀ hT (by omega))) (pow_nonneg (abs_nonneg _) _) hK
       _ = _ := by simp; ring

theorem vertex_transverse_fifth_bound (c : ℕ → ℕ → ℝ) {x y T D : ℝ} (hT : 0 ≤ T) (hx : |x| ≤ T)
    (hy : |y| ≤ T) (hD : 0 ≤ D) (h : ∀ i < 4, |c (i+2) (3-i)| ≤ D) :
    |vertexTransverseFifth c x y| ≤ 4*D*T^3 := by
  apply (abs_sum_le_sum_abs ..).trans
  calc ∑ i ∈ range 4, |c (i+2) (3-i)*x^i*y^(3-i)| ≤ ∑ _i ∈ range 4, D*T^3 := by
         apply sum_le_sum
         intro i hi
         have hi' := mem_range.mp hi
         rw [abs_mul,abs_mul,abs_pow,abs_pow,mul_assoc]
         apply mul_le_mul (h i hi') _ (by positivity) hD
         have hb := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx i) (pow_le_pow_left₀ (abs_nonneg _) hy (3-i))
           (by positivity) (pow_nonneg hT _)
         rwa [←pow_add,show i+(3-i)=3 by omega] at hb
       _ = _ := by simp; ring

theorem vertex_transverse_envelope (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T D K τ : ℝ} (hT : 1 ≤ T) (hTL : T/(P.L : ℝ) ≤ 1/8)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hτ : 0 ≤ τ) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2) :
    let c := vertexJetCoeff p
    (∀ i ≤ 5, |c 0 i| ≤ K*τ^2) → (∀ i < 4, |c (i+2) (3-i)| ≤ D*τ) →
    ∀ x y : ℝ, |x| ≤ T → |y| ≤ T →
    0 ≤ x^2*(vertexTransverseQuadratic c x y+4*D*T^3*τ)+x*vertexTransverseLinear c y+
      (6*K*T^5+8192*D*T^6)*τ^2 := by
  intro c hconst hfifth x y hx hy
  have ht := zero_lt_one.trans_le hT
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have htL : T ≤ (P.L : ℝ) := by have H := (div_le_iff₀ hL).mp hTL; linarith only [H,hL]
  have hxy : ‖(![x,y] : Fin 2 → ℝ)‖ ≤ T := by
    apply (pi_norm_le_iff_of_nonneg ht.le).mpr
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have hn := (Complex.nonneg_iff.mp (P.family.nonnegative ![x,y] (hxy.trans htL))).1
  let z : ℂ × ℂ := ((x : ℂ)/T,(y : ℂ)/T)
  have hz : ‖z‖ ≤ 1 := by
    apply max_le <;> change ‖(_ : ℂ)/T‖ ≤ 1 <;> rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real,Real.norm_of_nonneg ht.le,div_le_one ht] <;> assumption
  have H := vertex_physical_expansion P hp ht hTL ![x,y] hxy
  rw [← Complex.ofReal_sum,vertex_transverse_taylor] at H
  change 0 ≤ (P.f (realSlice ![x,y])).re at hn
  rw [H,Complex.add_re,Complex.ofReal_re] at hn
  let U := vertexSixthRemainder p T
  have hu := (le_abs_self (wienerEval U z).re).trans ((Complex.abs_re_le_norm _).trans
    ((wienerEval_norm U hz).trans (vertexSixthRemainder_bound P hp ht hTL)))
  change 0 ≤ x^2*(vertexTransverseQuadratic c x y+vertexTransverseFifth c x y)+
    x*vertexTransverseLinear c y+vertexTransverseConstant c y+(wienerEval U z).re at hn
  have h₅ := (le_abs_self _).trans (vertex_transverse_fifth_bound c ht.le hx hy (mul_nonneg hD hτ) hfifth)
  have h₀ := (le_abs_self _).trans (vertex_transverse_constant_bound c hT hy (mul_nonneg hK (sq_nonneg _)) hconst)
  rw [mul_div_assoc] at hu
  nlinarith only [hn,hu,h₀,mul_le_mul_of_nonneg_left h₅ (sq_nonneg x),
    mul_le_mul_of_nonneg_right htail (by positivity : 0 ≤ 8192*T^6)]

theorem vertex_transverse_quadratic_floor (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {R D K τ : ℝ} (hR : 0 ≤ R) (hTL : (R+1)/(P.L : ℝ) ≤ 1/8)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2) :
    let c := vertexJetCoeff p
    let T := R+1
    (∀ i ≤ 5, |c 0 i| ≤ K*τ^2) → (∀ i < 4, |c (i+2) (3-i)| ≤ D*τ) → c 4 0 ≤ D →
    ∀ x y : ℝ, |x| ≤ R → |y| ≤ R →
      -(4*D*T^3+D+6*K*T^5+8192*D*T^6)*τ ≤ vertexTransverseQuadratic c x y := by
  intro c T hc hf h₄ x y hx hy
  have hT : 1 ≤ T := by dsimp [T]; linarith only [hR]
  have H := vertex_transverse_envelope P hp hT hTL hD hK hτ.le htail hc hf
  let a := c 4 0
  let b := c 3 0+c 3 1*y
  let q := c 2 0+c 2 1*y+c 2 2*y^2
  have he (z : ℝ) : vertexTransverseQuadratic c z y=a*z^2+b*z+q := by
    dsimp only [vertexTransverseQuadratic,a,b,q]; ring
  have Hn := transverse_quadratic_floor (a := a) (b := b) (c := q)
    (ε := 4*D*T^3*τ) (L := vertexTransverseLinear c y) (C := (6*K*T^5+8192*D*T^6)*τ^2)
    hτ hτ₁ hx (fun z hz ↦ by
      rw [← he]
      exact H z y hz (hy.trans (by dsimp [T]; linarith : R ≤ T)))
  rw [he]
  apply le_of_mul_le_mul_left (a := τ) _ hτ
  change c 4 0 ≤ D at h₄
  change a ≤ D at h₄
  nlinarith only [Hn,mul_le_mul_of_nonneg_right h₄ (sq_nonneg τ)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
