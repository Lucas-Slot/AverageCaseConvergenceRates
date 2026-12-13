import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRepairFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRepairGrowth

/-! # Localized elliptic repair on a fixed bidisk

For a stationary real minimum, a uniformly elliptic leading quartic and a cubic
of size `O(U)` yield height `O(τ U^5)`. Quadratic growth of size `O(τ U^3)`
on the comparison disk gives height zero. Both certificates cover the same fixed
complex bidisk and have uniform bounds on all factors. -/

noncomputable section

open Set Metric Complex MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 1300000 in
theorem elliptic_localized_repair {c D : ℝ} (hc : 0 < c) (hD : 1 ≤ D) :
    ∃ L G H ε V : ℝ, 1 ≤ L ∧ 0 < G ∧ 0 < H ∧ 0 < ε ∧ 0 < V ∧
    ∀ {τ U c₀ : ℝ}, 0 < τ → 0 < U → U ≤ 1 → τ ≤ U → τ ≤ ε → L*U ≤ 1 → 0 ≤ c₀ → c₀ ≤ D →
    ∀ (q₂ q₃ q₄ : Polynomial ℝ) (E : BidiskWiener), q₂.natDegree ≤ 2 →
      q₃.natDegree ≤ 3 → q₄.natDegree ≤ 4 → ‖homogeneousWiener 2 q₂‖ ≤ D →
      ‖homogeneousWiener 3 q₃‖ ≤ D*U → ‖homogeneousWiener 4 q₄‖ ≤ D →
      (∀ x, c*ellipticRadius x^4 ≤ eval x (ellipticRow 4 q₄)) →
      wienerLow E=0 → ‖E‖ ≤ D*τ →
    ∀ f : (Fin 2 → ℂ) → ℂ, (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → f (realSlice x) =
      ((c₀+eval x (ellipticRow 2 q₂)+eval x (ellipticRow 3 q₃)+eval x (ellipticRow 4 q₄):ℝ):ℂ) +
        wienerEval E ((x 0:ℂ),(x 1:ℂ))) →
      (∀ x, ellipticRadius x ≤ L*U → c₀ ≤ (f (realSlice x)).re) →
      (∃ m ≤ 37, LocalSquareFactors f (1/2) (H*τ*U^5) V m) ∧
      ((∀ x, ellipticRadius x ≤ L*U → G*τ*U^3*ellipticRadius x^2 ≤ (f (realSlice x)).re-c₀) →
        ∃ m ≤ 37, LocalSquareFactors f (1/2) 0 V m) := by
  let L := 1+2*D/c
  let K := 1+3456*D^2/c
  let G := 2*((6*D)*L^3+K*L^2)
  let H := (6*D)*L^5+K*L^4
  let M := D+G+H
  let V := max (2*(18*M)^2) (5*(Real.sqrt (8*K)+Real.sqrt (9*c))^2)
  have hd := zero_lt_one.trans_le hD
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [div_nonneg (by positivity : 0 ≤ 2*D) hc.le]
  have hL₀ := zero_lt_one.trans_le hL
  have hK : 0 < K := by dsimp only [K]; positivity
  have hG : 0 < G := by dsimp only [G]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hD,hG,hH]
  have hM₀ := zero_lt_one.trans_le hM
  refine ⟨L,G,H,c/(2*K),V,hL,hG,hH,by positivity,lt_of_lt_of_le (by positivity : 0 < 2*(18*M)^2)
    (le_max_left ..),?_⟩
  intro τ U c₀ hτ hU hU₁ hτU hτ₁ hsize hc₀ hcD q₂ q₃ q₄ E hd₂ hd₃ hd₄ hq₂ hq₃ hq₄ hell h₀ hE f hf hmin
  let t := τ/U
  let a := K*τ*U/4
  let b := c*t/6
  have ht : 0 < t := div_pos hτ hU
  have ht₁ : t ≤ 1 := (div_le_one hU).mpr hτU
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have hτ' : τ ≤ 1 := hτU.trans hU₁
  have ha₄ : 4*a = K*τ*U := by dsimp only [a]; ring
  have hres : K*τ*U ≤ c/2 :=
    (mul_le_of_le_one_right (mul_nonneg hK.le hτ.le) hU₁).trans (by
      have hh := (le_div_iff₀ (show 0 < 2*K by positivity)).mp hτ₁
      linarith only [hh])
  have hb₃ : 3*b/t=c/2 := by dsimp only [b]; field_simp <;> norm_num
  have hab : (3*D*τ)^2 ≤ a*b/16 := by
    have he : a*b/16=K*c*τ^2/384 := by dsimp only [a,b,t]; field_simp; ring
    have hk : K*c=c+3456*D^2 := by dsimp only [K]; field_simp
    rw [he,hk]
    nlinarith only [mul_nonneg hc.le (sq_nonneg τ)]
  have hsqrt : 3*D*τ ≤ Real.sqrt a*Real.sqrt b/4 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,mul_pow (Real.sqrt a) (Real.sqrt b),Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
    norm_num only [show (4:ℝ)^2=16 by norm_num]
    exact hab
  let F := E + t • ellipticCubicTail q₃
  have hF : ‖F‖ ≤ Real.sqrt a*Real.sqrt b/4 := by
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    calc ‖E‖+t*‖ellipticCubicTail q₃‖ ≤ D*τ+t*(2*(D*U)) :=
           add_le_add hE (mul_le_mul_of_nonneg_left ((ellipticCubicTail_norm _).trans
             (mul_le_mul_of_nonneg_left hq₃ (by norm_num))) ht.le)
         _ = 3*D*τ := by dsimp only [t]; field_simp; ring
         _ ≤ _ := hsqrt
  have hF₀ : wienerLow F=0 := by
    simp [F,map_add,map_smul,h₀,ellipticCubicTail_low q₃ hd₃]
  have hfid (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 1/2) : f (realSlice x) =
      ((c₀+eval x (ellipticRow 2 q₂)+eval x (ellipticRow 3 q₃)+eval x (ellipticRow 4 q₄)-
        t*squaredDistance 0 x*eval x (ellipticRow 3 q₃):ℝ):ℂ) + wienerEval F ((x 0:ℂ),(x 1:ℂ)) := by
    let z : ℂ × ℂ := ((x 0:ℂ),(x 1:ℂ))
    have hx₁ := hx.trans (by norm_num : (1/2:ℝ) ≤ 1)
    have hz : ‖z‖ ≤ 1 := max_le (by simpa only [z,Complex.norm_real] using (norm_le_pi_norm x 0).trans hx₁)
      (by simpa only [z,Complex.norm_real] using (norm_le_pi_norm x 1).trans hx₁)
    have he : wienerEval F z = wienerEval E z + (t:ℂ)*wienerEval (ellipticCubicTail q₃) z := by
      change wienerCharacter z hz (E+t • _) = _
      rw [map_add,map_smul,Complex.real_smul]
      rfl
    rw [hf x hx₁,he,ellipticCubicTail_real q₃ hd₃ hx₁]
    push_cast
    ring
  have hD₃ : D ≤ c/2*L := by dsimp only [L]; field_simp; nlinarith only [hc]
  have hDM : D ≤ M := by dsimp only [M]; linarith only [hG,hH]
  have hsmall (n : ℕ) {w : ℝ} (hw : 0 ≤ w) :
      w*τ*U^n ≤ w := (mul_le_of_le_one_right (mul_nonneg hw hτ.le) (pow_le_one₀ hU.le hU₁)).trans
        (mul_le_of_le_one_right hw hτ')
  have doRepair (curv shift : ℝ) (hcurv : 0 ≤ curv) (hshift : 0 ≤ shift) (hcM : curv ≤ M)
      (hsM : shift ≤ M) (hpay : G*τ*U^3 ≤ curv ∨ H*τ*U^5 ≤ shift)
      (hg : ∀ x, ellipticRadius x ≤ L*U → curv*ellipticRadius x^2 ≤ (f (realSlice x)).re-c₀) :
      ∃ m ≤ 37, LocalSquareFactors f (1/2) shift V m := by
    have hcomp := elliptic_quartic_comparison h₀ hE hsize hf hg
    have hcomp' (x) (hx : ellipticRadius x ≤ L*U) := hcomp x hx
    have hcoeff : 6*(D*τ)=(6*D)*τ := by ring
    simp only [hcoeff] at hcomp'
    have hquad := elliptic_growth_quadratic q₂ q₃ q₄ hd₂ hd₃ hd₄ (mul_pos hL₀ hU) hcomp'
    have hquad' (x) : curv/2*ellipticRadius x^2 ≤ eval x (ellipticRow 2 q₂) :=
      (mul_le_mul_of_nonneg_right (by linarith only [hcurv] : curv/2 ≤ curv) (sq_nonneg _)).trans (hquad x)
    have hcubic (x) : -(D*U*ellipticRadius x^3) ≤ eval x (ellipticRow 3 q₃) := by
      apply neg_le.mp
      exact (neg_le_abs _).trans ((ellipticRow_global_bound (by decide) q₃ hd₃ x).trans
        (mul_le_mul_of_nonneg_right hq₃ (pow_nonneg (ellipticRadius_nonneg x) _)))
    have hpos := ellipticRepairQuartic_nonneg _ _ _ hc (show 0 ≤ 6*D by positivity) hK.le
      hL₀.le hU.le hτ.le hcurv hshift hD₃ hres hpay hquad' hcubic hell hcomp'
    have hfour (x) : (4*a+3*b/t)*(squaredDistance 0 x)^2 ≤ eval x (ellipticRow 4 q₄) := by
      rw [ha₄,hb₃,← ellipticRadius_sq,← pow_mul]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hres]) (pow_nonneg (ellipticRadius_nonneg x) _)).trans (hell x)
    have hbound {k : ℕ} (q : Polynomial ℝ) (h : ‖homogeneousWiener k q‖ ≤ D)
        (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 1) : eval x (ellipticRow k q) ≤ M := by
      have H' := wienerQuartic_growth (homogeneousWiener k q) x
      rw [max_eq_left hx,one_pow,mul_one] at H'
      exact (le_abs_self _).trans (H'.trans (h.trans hDM))
    obtain ⟨m,hm,Hm⟩ := elliptic_repair_factors (ellipticRow 2 q₂) (ellipticRow 3 q₃) (ellipticRow 4 q₄)
      (wienerQuartic_degree _) (wienerQuartic_degree _) (wienerQuartic_degree _) hc₀ hcurv hshift ha hb ht ht₁ hM
      (hcD.trans hDM) hcM hsM (fun x hx ↦ ⟨hbound _ hq₂ _ hx,hbound _ (hq₃.trans
        (mul_le_of_le_one_right hd.le hU₁)) _ hx,hbound _ hq₄ _ hx⟩)
      (fun x ↦ (ellipticRadius_sq x) ▸ hquad' x) hfour (ha₄.symm ▸ hpos) F hF₀ hF hfid
    have hKa : a ≤ K := by
      have hh : K*τ*U ≤ K := by simpa only [pow_one] using hsmall 1 hK.le
      dsimp only [a]
      linarith only [hh,hK]
    have hcb : b ≤ c := by dsimp only [b]; linarith only [mul_le_of_le_one_right hc.le ht₁,hc]
    refine ⟨m,hm,Hm.mono le_rfl (max_le_max le_rfl ?_)⟩
    gcongr
  constructor
  · apply doRepair 0 (H*τ*U^5) le_rfl (by positivity) hM₀.le
      ((hsmall 5 hH.le).trans (by dsimp only [M]; linarith only [hd,hG])) (Or.inr le_rfl)
    intro x hx
    simpa only [zero_mul] using sub_nonneg.mpr (hmin x hx)
  · intro hg
    exact doRepair (G*τ*U^3) 0 (by positivity) le_rfl
      ((hsmall 3 hG.le).trans (by dsimp only [M]; linarith only [hd,hH])) hM₀.le (Or.inl le_rfl) hg

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
