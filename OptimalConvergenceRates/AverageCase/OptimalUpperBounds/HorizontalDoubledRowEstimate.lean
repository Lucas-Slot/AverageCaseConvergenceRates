import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalDivisionEstimate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalDoubledRowBounds

/-! Effective comparison of the doubled cubic rows with the real horizontal
quadratic and cubic jets. Both the defect and the loss of leading norm are
linear in the fourth root of the input tolerance. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

private theorem norm_pair_rows_le {ι : Type*} [Fintype ι] {a b : ι → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) : ‖(Sum.elim a b : ι ⊕ ι → ℂ)‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  cases i with
  | inl i => exact (norm_le_pi_norm a i).trans ha
  | inr i => exact (norm_le_pi_norm b i).trans hb

private theorem paired_dot {ι : Type*} [Fintype ι] (a b c d : ι → ℂ) :
    (Sum.elim a b : ι ⊕ ι → ℂ) ⬝ᵥ Sum.elim c d = a ⬝ᵥ c+b ⬝ᵥ d := by
  simp [dotProduct,Fintype.sum_sum_type]

private theorem real_row_dot {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    complexRow a ⬝ᵥ complexRow b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [complexRow,dotProduct]

def horizontalDoubledCost (T : ℝ) : ℝ :=
  let Z := 2*(T+1)
  let E := 4*(1+T)
  let H := 2*T*E*(Z+T)
  1+E+2*H+11*T^3

theorem horizontal_doubled_cost_polynomial {ι : Type*} {N : ι → ℕ} {T : ι → ℝ}
    (hT : CutoffPolynomialBound N T) : CutoffPolynomialBound N (fun i ↦ horizontalDoubledCost (T i)) := by
  dsimp only [horizontalDoubledCost]
  repeat' first | exact hT | apply CutoffPolynomialBound.const | apply CutoffPolynomialBound.add |
    apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.pow

theorem one_le_horizontalDoubledCost {T : ℝ} (hT : 0 ≤ T) : 1 ≤ horizontalDoubledCost T := by
  dsimp only [horizontalDoubledCost]
  exact ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))

theorem quantitative_doubled_rows {ι : Type*} [Fintype ι] (g : FiniteAxisJets ι) (z : FiniteCoefficients ι)
    {T b : ℝ} (hT : 2 ≤ T) (hc : (Fintype.card ι : ℝ) ≤ T) (hg : ‖g‖ ≤ T)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hnear : axisMomentError g+‖z-referenceData g‖ ≤ b^4) :
    ‖doubledData z‖ ≤ 2*(T+1) ∧
      1 ≤ ‖leading (doubledData z).2‖+horizontalDoubledCost T*b ∧
      cancellationDefect (doubledData z) ≤ horizontalDoubledCost T*b := by
  let p := z.1
  let r := z.2
  let R := (doubledData z).2
  let W := complexRow (g 2)
  let V := complexRow (g 3)
  let w : ι ⊕ ι → ℂ := Sum.elim W 0
  let v : ι ⊕ ι → ℂ := Sum.elim V W
  let Z := 2*(T+1)
  let E := 4*(1+T)
  let H := 2*T*E*(Z+T)
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ := zero_le_one.trans hT₁
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hE₁ : 1 ≤ E := by dsimp only [E]; linarith
  have hb₄ : b^4 ≤ b := by simpa only [pow_one] using pow_le_pow_of_le_one hb hb₁ (by decide : 1 ≤ 4)
  have hb₂ : b^2 ≤ b := by simpa only [pow_one] using pow_le_pow_of_le_one hb hb₁ (by decide : 1 ≤ 2)
  have hm := (le_add_of_nonneg_right (norm_nonneg (z-referenceData g))).trans hnear
  have hz := (le_add_of_nonneg_left (show 0 ≤ axisMomentError g from norm_nonneg _)).trans hnear
  obtain ⟨hg₀,hg₁,hww,hvw⟩ := jets_of_small_moment_error g hT₁ hc hg hb hb₁ hm
  have hp : ‖p‖ ≤ b := by
    have H := (le_max_left ..).trans hz
    change ‖p-0‖ ≤ b^4 at H
    simpa only [sub_zero] using H.trans hb₄
  have hrow (k : Fin 4) : ‖r k-complexRow (g (k.castLE (by decide : 4 ≤ 6)))‖ ≤ b :=
    (norm_le_pi_norm (r-(referenceData g).2) k).trans (((le_max_right ..).trans hz).trans hb₄)
  have hrnorm (u : ι → ℝ) : ‖complexRow u‖ ≤ ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
      simpa only [complexRow,Complex.norm_real] using norm_le_pi_norm u i
  have hgrow (k : Fin 6) := (hrnorm (g k)).trans ((norm_le_pi_norm g k).trans hg)
  have hr (k : Fin 4) : ‖r k‖ ≤ T+1 := (norm_le_norm_sub_add (r k) (complexRow (g (k.castLE (by decide))))).trans
    (by linarith only [hrow k,hgrow (k.castLE (by decide)),hb₁])
  have hzer : ‖r 0‖ ≤ 2*b := (norm_le_norm_sub_add (r 0) (complexRow (g 0))).trans
    ((add_le_add (hrow 0) ((hrnorm (g 0)).trans (hg₀.trans hb₂))).trans_eq (by ring))
  have hone : ‖r 1‖ ≤ (1+2*T)*b := (norm_le_norm_sub_add (r 1) (complexRow (g 1))).trans
    ((add_le_add (hrow 1) ((hrnorm (g 1)).trans hg₁)).trans_eq (by ring))
  have hsm (k : Fin 4) : ‖p k • r 3‖ ≤ b*(T+1) := by
    rw [norm_smul]
    exact mul_le_mul ((norm_le_pi_norm p k).trans hp) (hr 3) (norm_nonneg _) hb
  let prev : Fin 4 → ι → ℂ := ![0,r 0,r 1,r 2]
  have hid (k : Fin 4) : R k = Sum.elim (r k) (prev k-p k • r 3) := by
    funext j
    cases j <;> fin_cases k <;> rfl
  have hp₁ (k : Fin 4) : ‖prev k‖ ≤ T+1 := by
    fin_cases k
    · change ‖(0 : ι → ℂ)‖ ≤ T+1
      rw [norm_zero]; positivity
    all_goals exact hr _
  have hRT (k : Fin 4) : ‖R k‖ ≤ Z := by
    rw [hid]
    apply norm_pair_rows_le hZ
    · exact (hr k).trans (by dsimp only [Z]; linarith)
    · apply (norm_sub_le ..).trans
      have hh := (hsm k).trans (mul_le_of_le_one_left (by positivity) hb₁)
      dsimp only [Z]; linarith only [hp₁ k,hh]
  have hZall : ‖doubledData z‖ ≤ Z := max_le (hp.trans (hb₁.trans (by dsimp only [Z]; linarith)))
    ((pi_norm_le_iff_of_nonneg hZ).mpr hRT)
  have hEb : b ≤ E*b := le_mul_of_one_le_left hb hE₁
  have h₁ : ‖R 1‖ ≤ E*b := by
    rw [hid]
    apply norm_pair_rows_le (mul_nonneg hE hb)
    · apply hone.trans (mul_le_mul_of_nonneg_right _ hb)
      dsimp only [E]; linarith
    · change ‖r 0-p 1 • r 3‖ ≤ _
      apply (norm_sub_le ..).trans
      dsimp only [E]; nlinarith only [hzer,hsm 1,mul_nonneg hT₀ hb,hb]
  have h₂ : ‖R 2-w‖ ≤ E*b := by
    rw [show R 2-w = Sum.elim (r 2-W) (r 1-p 2 • r 3) by
      funext i; cases i <;> simp [hid,w,prev]]
    apply norm_pair_rows_le (mul_nonneg hE hb) ((hrow 2).trans hEb)
    apply (norm_sub_le ..).trans
    dsimp only [E]; nlinarith only [hone,hsm 2,mul_nonneg hT₀ hb,hb]
  have h₃ : ‖R 3-v‖ ≤ E*b := by
    rw [show R 3-v = Sum.elim (r 3-V) ((r 2-W)-p 3 • r 3) by
      funext i; cases i <;> simp [hid,v,prev] <;> abel]
    apply norm_pair_rows_le (mul_nonneg hE hb) ((hrow 3).trans hEb)
    apply (norm_sub_le ..).trans
    have hW : ‖r 2-W‖ ≤ b := hrow 2
    dsimp only [E]; nlinarith only [hW,hsm 3,mul_nonneg hT₀ hb,hb]
  have hw : ‖w‖ ≤ T := norm_pair_rows_le hT₀ (hgrow 2) (by rwa [norm_zero])
  have hv : ‖v‖ ≤ T := norm_pair_rows_le hT₀ (hgrow 3) (hgrow 2)
  have hcard : (Fintype.card (ι ⊕ ι) : ℝ) ≤ 2*T := by rw [Fintype.card_sum,Nat.cast_add]; linarith
  have diff {a b' c d : ι ⊕ ι → ℂ} (ha : ‖a-c‖ ≤ E*b) (hb' : ‖b'‖ ≤ Z)
      (hc' : ‖c‖ ≤ T) (hd : ‖b'-d‖ ≤ E*b) : ‖a ⬝ᵥ b'-c ⬝ᵥ d‖ ≤ H*b :=
    (norm_dot_sub_dot_le_card ..).trans (by
      calc _ ≤ (2*T)*((E*b)*Z+T*(E*b)) := by gcongr
           _ = _ := by dsimp only [H]; ring)
  have hww' : ‖w ⬝ᵥ w-1‖ ≤ 7*T^3*b := by simpa [w,W,paired_dot,real_row_dot,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hww
  have hvw' : ‖v ⬝ᵥ w‖ ≤ 4*T^3*b := by simpa [v,w,V,W,paired_dot,real_row_dot,Complex.norm_real,Real.norm_eq_abs] using hvw
  have normww := (norm_sub_le_norm_sub_add_norm_sub (R 2 ⬝ᵥ R 2) (w ⬝ᵥ w) 1).trans
    (add_le_add (diff h₂ (hRT 2) hw h₂) hww')
  have normvw := (norm_le_norm_sub_add (R 3 ⬝ᵥ R 2) (v ⬝ᵥ w)).trans
    (add_le_add (diff h₃ (hRT 2) hv h₂) hvw')
  have hnorm : 1 ≤ ‖v ⬝ᵥ v‖+7*T^3*b := by
    have hh := (abs_le.mp hww).1
    have hvv : 0 ≤ g 3 ⬝ᵥ g 3 := sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hww₀ : 0 ≤ g 2 ⬝ᵥ g 2 := sum_nonneg fun i _ ↦ mul_self_nonneg _
    rw [show v ⬝ᵥ v = ((g 3 ⬝ᵥ g 3+g 2 ⬝ᵥ g 2 : ℝ) : ℂ) by
      rw [Complex.ofReal_add]; exact (paired_dot V W V W).trans (congrArg₂ (·+·) (real_row_dot ..) (real_row_dot ..)),
      Complex.norm_real,Real.norm_of_nonneg (add_nonneg hvv hww₀)]
    linarith only [hh,hvv]
  have hlead := norm_le_norm_sub_add (v ⬝ᵥ v) (R 3 ⬝ᵥ R 3)
  rw [norm_sub_rev] at hlead
  refine ⟨hZall,?_,?_⟩
  · change 1 ≤ ‖R 3 ⬝ᵥ R 3‖+(1+E+2*H+11*T^3)*b
    nlinarith only [hnorm,hlead,diff h₃ (hRT 3) hv h₃,hb,mul_nonneg hE hb,mul_nonneg hH hb,mul_nonneg (pow_nonneg hT₀ 3) hb]
  · change ‖p‖+‖R 1‖+‖R 2 ⬝ᵥ R 2-1‖+‖R 3 ⬝ᵥ R 2‖ ≤ (1+E+2*H+11*T^3)*b
    linarith only [hp,h₁,normww,normvw]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
