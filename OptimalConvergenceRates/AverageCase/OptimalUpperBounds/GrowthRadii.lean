import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DistantGrowthTest

/-! A choice of the fixed inner and outer radii and the growth threshold
that works for both locations of the minimizer. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem growth_radii {T : ℝ} (hT : 0 ≤ T) :
    ∃ A L₀ L R C : ℝ, 0 ≤ A ∧ 1 ≤ L₀ ∧ 1 ≤ L ∧ 1 ≤ R ∧ 1 ≤ C ∧
      Real.sqrt L₀+2 ≤ A ∧ Real.sqrt L₀ < R ∧ Real.sqrt L < R ∧ 2*T+A < R ∧
      ∀ {ε K κ : ℝ}, 0 ≤ ε → 0 ≤ K → 0 < κ → C*(ε+K) ≤ κ →
        K*R^3 ≤ κ/2 ∧ K*R^5 ≤ κ ∧
        4*(K*R^5)/R^2+(4*ε+κ/L)*(2*(T+A)^2) ≤ (κ/2)/8 ∧
        K*T^5+(4*ε+κ/L₀^2)*(2*T^2)^2 ≤ κ/2 := by
  let d := 16*(1+T)
  let A := d+2
  let w := 1+T+A
  let L := (16*w)^2
  let R := 32*w
  let C := 1024*(1+R)^5
  have hd : 1 ≤ d := by dsimp [d]; linarith
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hw : 1 ≤ w := by dsimp [w]; linarith
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hR₀ := zero_lt_one.trans_le hR
  have hL : 1 ≤ L := one_le_pow₀ (by dsimp only [w] at *; linarith : 1 ≤ 16*w)
  have hd₀ := zero_lt_one.trans_le hd
  have hw₀ := zero_lt_one.trans_le hw
  have hC : 1 ≤ C := by dsimp [C]; linarith only [one_le_pow₀ (by linarith only [hR] : 1 ≤ 1+R) (n := 5)]
  refine ⟨A,d^2,L,R,C,hA,one_le_pow₀ hd,hL,hR,hC,?_,?_,?_,?_,?_⟩
  · rw [Real.sqrt_sq hd₀.le]
  · rw [Real.sqrt_sq hd₀.le]
    dsimp [R,w,A]; linarith
  · rw [show L=(16*w)^2 from rfl,Real.sqrt_sq (by positivity)]
    dsimp only [R]; linarith
  · dsimp [R,w]; linarith
  intro ε K κ hε hK hκ hsmall
  have hU : 0 ≤ ε+K := add_nonneg hε hK
  have hbound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ R) {j : ℕ} (hj : j ≤ 5) :
      1024*((ε+K)*x^j) ≤ κ := by
    have H := (pow_le_pow_left₀ hx (hx'.trans (by linarith : R ≤ 1+R)) j).trans
      (pow_le_pow_right₀ (by linarith only [hR] : 1 ≤ 1+R) hj)
    calc _ ≤ 1024*((ε+K)*(1+R)^5) := by gcongr
         _ = C*(ε+K) := by dsimp [C]; ring
         _ ≤ _ := hsmall
  have hT' : T ≤ R := by dsimp [R,w]; linarith
  have hTA : T+A ≤ R := by dsimp [R,w]; linarith
  have hE (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ R) (j : ℕ) (hj : j ≤ 5) :
      1024*(ε*x^j) ≤ κ ∧ 1024*(K*x^j) ≤ κ := by
    have H := hbound hx hx' hj
    have he := mul_nonneg hε (pow_nonneg hx j)
    have hk := mul_nonneg hK (pow_nonneg hx j)
    constructor <;> linarith only [H,he,hk]
  have hk₃ := (hE R hR₀.le le_rfl 3 (by decide)).2
  have hk₅ := (hE R hR₀.le le_rfl 5 (by decide)).2
  refine ⟨by linarith,by linarith,?_,?_⟩
  · have H := (hE (T+A) (add_nonneg hT hA) hTA 2 (by decide)).1
    have hta : (T+A)^2 ≤ w^2 := pow_le_pow_left₀ (add_nonneg hT hA) (by dsimp [w]; linarith) 2
    have hfrac : κ/L*(2*(T+A)^2) ≤ κ/128 := by
      have hh := mul_le_mul_of_nonneg_left hta (by positivity : 0 ≤ κ/L*2)
      have he : κ/L*2*w^2=κ/128 := by dsimp [L]; field_simp; ring
      rw [← he]; linarith only [hh]
    have he : 4*(K*R^5)/R^2=4*(K*R^3) := by field_simp
    rw [he]; linarith only [hfrac,H,hk₃,hκ]
  · have H := (hE T hT hT' 4 (by decide)).1
    have H' := (hE T hT hT' 5 (by decide)).2
    have ht : T^4 ≤ (d/16)^4 := pow_le_pow_left₀ hT (by dsimp [d]; linarith) 4
    have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ κ/(d^2)^2*4)
    have he : κ/(d^2)^2*4*(d/16)^4=κ/16384 := by field_simp <;> norm_num
    rw [he] at hh
    linarith only [hh,H,H',hκ]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
