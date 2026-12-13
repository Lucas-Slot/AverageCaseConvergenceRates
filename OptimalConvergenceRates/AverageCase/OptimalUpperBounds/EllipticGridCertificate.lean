import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticDominatingSlot
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticAngularRows

/-! A large harmonic slot forces an exact certificate on one of seventeen
fixed disks. The threshold is linear in the tail ratio, uniformly over
the four slot sizes and their relative orders. -/

noncomputable section

open Set Metric Complex Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_grid_certificate {M₀ B D S₀ : ℝ} (hM : 1 ≤ M₀) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hS : 0 ≤ S₀) :
    ∃ M K L : ℝ, M₀ ≤ M ∧ 1 ≤ K ∧ 0 < L ∧ ∀ {τ : ℝ}, 0 < τ →
      ∀ (s : Fin 4 → ℝ) (q : Fin 4 → ℝ[X]), (∀ i, 0 ≤ s i ∧ s i ≤ S₀) →
      (∀ i, (q i).natDegree ≤ i.val+1) → (∀ i, s i ≤ ‖circleEval (q i)‖) →
      (∀ i k, |(q i).coeff k| ≤ B*s i) → (∃ i, L*τ < s i) →
      ∃ n : Fin 17, let T := angularRadiusGrid M K n
        M ≤ T ∧ T ≤ angularRadiusGrid M K 16 ∧
        ∀ (g : WienerPair) (Q : MvPolynomial (Fin 2) ℝ) (A tail : BidiskWiener) (H : WienerPair) {h W : ℝ},
        Q.totalDegree ≤ 4 → 0 ≤ W →
        (∀ x : Fin 2 → ℝ, h*‖x‖^4 ≤ MvPolynomial.eval x Q ∧ MvPolynomial.eval x Q ≤ W*‖x‖^4) →
        256*(‖A‖+2*‖tail‖) ≤ h →
        HasWienerGradient (perturbedQuarticValue Q A) g → HasWienerGradient (wienerEval tail) H →
        (∀ a b : ℝ, ‖((a:ℂ),(b:ℂ))‖ ≤ 1 → 0 ≤ (perturbedQuarticValue Q A ((1/2:ℝ) • ((a:ℂ),(b:ℂ)))+
          wienerEval tail ((1/2:ℝ) • ((a:ℂ),(b:ℂ)))).re) →
        (‖g.1-homogeneousWiener 3 (X*(1+X^2))‖+‖g.2-homogeneousWiener 3 (1+X^2)‖)*(6*(1+2*B)) ≤ 1/16 →
        ‖ellipticRotation g-angularSeriesAt T q‖ ≤ D*(T*τ+s 3/T) → ‖H‖ ≤ D*T*τ → ‖tail‖ ≤ D*T*τ →
        ∃ m ≤ 6, LocalSquareFactors (fun z : Fin 2 → ℂ ↦ perturbedQuarticValue Q A (z 0,z 1)+
          wienerEval tail (z 0,z 1)) (1/4) 0 (81*(16*(W+‖A‖+2*‖tail‖))) m := by
  let M := max M₀ (384*D)
  let K := max 1 (7680*B)
  let R := angularRadiusGrid M K 16
  let C := 6*(1+2*B)
  let X₀ := 1024*(D+1)*(C*S₀+13)
  let L := R^4*X₀
  have hM₁ : 1 ≤ M := hM.trans (le_max_left ..)
  have hK : 1 ≤ K := le_max_left ..
  have hR : 0 < R := Real.exp_pos _
  have hC : 0 < C := by dsimp [C]; positivity
  have hX : 0 < X₀ := by dsimp [X₀]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨M,K,L,le_max_left ..,hK,hL,?_⟩
  intro τ hτ s q hs hdeg hval hc hs'
  obtain ⟨v,hv⟩ := hs'
  obtain ⟨n,hT,hTR,i,hp,hg,h₄,hd,hval',hc',hang⟩ := elliptic_dominating_slot hM₁ hK hB s (fun i ↦ (hs i).1)
    ⟨v,(mul_pos hL hτ).trans hv⟩ q hdeg hval hc
  let T := angularRadiusGrid M K n
  let h := s i*T^i.val/T^3
  have hT' : 1 ≤ T := hM₁.trans hT
  have ht : 0 < T := zero_lt_one.trans_le hT'
  have h₀ : 0 < h := hp
  have hu : h ≤ S₀ := by
    change s i*T^i.val/T^3 ≤ S₀
    rw [div_le_iff₀ (pow_pos ht 3)]
    exact mul_le_mul (hs i).2 (pow_le_pow_right₀ hT' (by omega)) (pow_nonneg ht.le _) hS
  have hτh : X₀*(T*τ) ≤ h := by
    have H := (div_le_iff₀ (pow_pos hR 3)).mp (hg v)
    apply (le_of_mul_le_mul_right (a := R^3) _ (pow_pos hR 3))
    calc _ ≤ (X₀*(R*τ))*R^3 := by gcongr
         _ = L*τ := by dsimp only [L]; ring
         _ ≤ _ := hv.le.trans H
  have hC₀ : 0 ≤ C*S₀ := mul_nonneg hC.le hS
  have hXbig : 1024*(D*(C*S₀+12)) ≤ X₀ := by
    dsimp only [X₀]; nlinarith only [hC₀,hD]
  have hXsmall : 384*D ≤ X₀ := by
    dsimp only [X₀]; nlinarith only [hD,hC₀,mul_nonneg hD hC₀]
  have hsmall : D*(T*τ) ≤ h/384 := by linarith only [hτh,mul_le_mul_of_nonneg_right hXsmall (mul_pos ht hτ).le]
  have hRsmall : D*(s 3/T) ≤ h/384 := by
    rw [←mul_div_assoc,div_le_div_iff₀ ht (by norm_num)]
    have H := mul_le_mul_of_nonneg_right ((le_max_right M₀ (384*D)).trans hT) h₀.le
    nlinarith only [H,mul_le_mul_of_nonneg_left h₄ hD]
  have hothers : (20*B/K)*h ≤ h/384 := by
    have H : 20*B/K ≤ 1/384 := (div_le_iff₀ (zero_lt_one.trans_le hK)).mpr (by linarith only [le_max_right (1:ℝ) (7680*B)])
    linarith only [mul_le_mul_of_nonneg_right H h₀.le]
  let J := C+12/h
  have hJ : 0 < J := by dsimp [J]; positivity
  have hcost : J*(D*T*τ) ≤ 1/1024 := by
    apply (le_of_mul_le_mul_right (a := h) _ h₀)
    calc _ = (C*h+12)*(D*T*τ) := by dsimp [J]; field_simp <;> ring
         _ ≤ (C*S₀+12)*(D*T*τ) := by gcongr
         _ ≤ _ := by nlinarith only [hτh,mul_le_mul_of_nonneg_right hXbig (mul_pos ht hτ).le]
  refine ⟨n,hT,hTR,?_⟩
  intro g Q A tail H b W hQ hW hfloor hab hf hgrad hpos hbulk hrot hgradT htail
  let g₀ := angularPolynomialAt T q i
  have herr : ‖ellipticRotation g-homogeneousWiener (i.val+1) g₀‖ ≤ h/128 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (angularSeriesAt T q) _).trans (by linarith only [hrot,hang,hothers,hRsmall,hsmall])
  have hs₁ := mul_le_mul_of_nonneg_left hgradT hJ.le
  have hs₂ := mul_le_mul_of_nonneg_left htail hJ.le
  have he := elliptic_angular_certificate g₀ (j := i.val+1) (by omega) hd h₀ hB hval' hc' g.1 g.2
    ((2:ℝ) • seriesMonomial (0,1)) ((-2:ℝ) • seriesMonomial (1,0)) Q A tail H hQ hW hfloor hab hf hgrad hpos
  dsimp only at he
  rw [←ellipticRotation_apply g] at he
  have hn (k : ℕ × ℕ) (r : ℝ) : ‖r • seriesMonomial k‖=|r| := by simp [norm_smul]
  simp only [hn,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),max_self] at he
  rw [show 6*(1+2*B)+2*(6*h⁻¹)=J by dsimp [J,C]; ring] at he
  apply he
  · have H := mul_le_mul_of_nonneg_right herr (by positivity : 0 ≤ 6*h⁻¹)
    have hunit : h/128*(6*h⁻¹)=6/128 := by field_simp
    linarith only [H,hunit,hbulk]
  · linarith only [hs₁,hcost]
  · linarith only [hs₂,hcost]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
