import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseMatrixSlope

/-! Estimates at the stationary test point of the scalar quadratic
with margin. Multiplication by the transverse minimum controls the four
powers of its displacement that enter the Taylor error. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_test_displacement {B P margin Z τ : ℝ} (hP : 0 < P) (hmargin : 2*margin ≤ P)
    (hB : |B| ≤ Z*τ*Real.sqrt P) :
    let x := -B/(2*(P-margin))
    |x| *Real.sqrt P ≤ Z*τ ∧ ((Z*τ)^2 ≤ P → |x| ≤ 1) ∧
      x*B+x^2*(P-margin)= -(B^2/(4*(P-margin))) := by
  intro x
  have hd : 0 < P-margin := by linarith only [hmargin,hP]
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hs₂ := Real.sq_sqrt hP.le
  have he : |x| *(2*(P-margin))=|B| := by
    dsimp only [x]
    have hd' : 0 < 2*(P-margin) := by positivity
    rw [abs_div,abs_neg,abs_of_pos hd',div_mul_cancel₀ _ hd'.ne']
  have h := mul_le_mul_of_nonneg_left (by linarith only [hmargin] : P ≤ 2*(P-margin)) (abs_nonneg x)
  have hx : |x| *Real.sqrt P ≤ Z*τ := by
    apply le_of_mul_le_mul_right (a := Real.sqrt P) _ hs
    calc |x| *Real.sqrt P*Real.sqrt P=|x| *P := by rw [mul_assoc,←sq,hs₂]
         _ ≤ _ := h.trans (he.le.trans hB)
  refine ⟨hx,?_,?_⟩
  · intro hsmall
    have H := (sq_le_sq₀ (by linarith only [hx,mul_nonneg (abs_nonneg x) hs.le]) hs.le).mp (hsmall.trans_eq hs₂.symm)
    exact le_of_mul_le_mul_right (a := Real.sqrt P) ((hx.trans H).trans_eq (one_mul _).symm) hs
  · dsimp only [x]; field_simp [hd.ne']; ring

theorem transverse_displacement_powers {u s v M Z τ : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hv : 0 ≤ v) (hvP : v ≤ s^2) (hvM : v ≤ M) (hτ : 0 < τ) (hτP : τ ≤ s^2)
    (h : u*s ≤ Z*τ) :
    v*u ≤ (M+1)*(Z*τ) ∧ v*u^2 ≤ Z^2*τ^2 ∧ v*s*u^3 ≤ Z^3*τ^3 ∧ v*u^4 ≤ Z^4*τ^3 := by
  have hM := hv.trans hvM
  have hvs : v ≤ (M+1)*s := by
    rcases le_total s 1 with hsmall|hlarge
    · nlinarith only [hvP,mul_le_mul_of_nonneg_left hsmall hs,mul_nonneg hM hs]
    · linarith only [hvM,le_mul_of_one_le_right (by positivity : 0 ≤ M+1) hlarge]
  have h₂ := pow_le_pow_left₀ (mul_nonneg hu hs) h 2
  have h₃ := pow_le_pow_left₀ (mul_nonneg hu hs) h 3
  have h₄ := pow_le_pow_left₀ (mul_nonneg hu hs) h 4
  have hτv := mul_le_mul hvP hτP hτ.le (sq_nonneg s)
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hvs hu,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ M+1)]
  · nlinarith only [mul_le_mul_of_nonneg_right hvP (sq_nonneg u),h₂]
  · nlinarith only [mul_le_mul_of_nonneg_right hvP (by positivity : 0 ≤ s*u^3),h₃]
  · apply le_of_mul_le_mul_right (a := τ) _ hτ
    nlinarith only [mul_le_mul_of_nonneg_right hτv (pow_nonneg hu 4),h₄]

def transverseMinorCost (M K D G J V : ℝ) :=
  (9*D+J)*K^2+G*K^3+D*K^4+D*(M+1)*K+M*V

theorem transverse_test_errors {u s v M K D G J V τ Y : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hv : 0 ≤ v) (hvP : v ≤ s^2) (hvM : v ≤ M) (hτ : 0 < τ) (hτP : τ ≤ s^2) (hY : 1 ≤ Y)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hG : 0 ≤ G) (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (h : u*s ≤ (K*Y^4)*τ) :
    v*((9*D*Y^4+J)*τ*u^2+G*s*u^3+D*u^4+D*τ^2*Y^5*u+V*Y^7*τ^3) ≤ transverseMinorCost M K D G J V*τ^3*Y^16 := by
  have hM := hv.trans hvM
  have hy := zero_lt_one.trans_le hY
  obtain ⟨h₁,h₂,h₃,h₄⟩ := transverse_displacement_powers hu hs hv hvP hvM hτ hτP h
  have H (n : ℕ) (hn : n ≤ 16) (a : ℝ) (ha : 0 ≤ a) : a*Y^n ≤ a*Y^16 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY hn) ha
  have H₀ := mul_le_mul_of_nonneg_right hvM (by positivity : 0 ≤ V*Y^7*τ^3)
  have H₁ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ D*τ^2*Y^5)
  have H₂ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (9*D*Y^4+J)*τ)
  have H₃ := mul_le_mul_of_nonneg_right h₃ hG
  have H₄ := mul_le_mul_of_nonneg_right h₄ hD
  unfold transverseMinorCost
  nlinarith only [H₀,H₁,H₂,H₃,H₄,
    H 12 (by decide) (9*D*K^2*τ^3) (by positivity),H 8 (by decide) (J*K^2*τ^3) (by positivity),
    H 12 (by decide) (G*K^3*τ^3) (by positivity),H 9 (by decide) (D*(M+1)*K*τ^3) (by positivity),
    H 7 (by decide) (M*V*τ^3) (by positivity)]

theorem transverse_test_minor {B C P b a v M K D G J V margin τ Y : ℝ}
    (hv : 0 < v) (hvP : v ≤ P) (hvM : v ≤ M) (hτ : 0 < τ) (hτP : τ ≤ P) (hY : 1 ≤ Y)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hG : 0 ≤ G) (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (hmargin : 2*margin ≤ P) (hm : margin ≤ J*τ)
    (hB : |B| ≤ (K*Y^4)*τ*Real.sqrt P) (hb : |b| ≤ G*Real.sqrt P) (ha : |a| ≤ D)
    (hsmall : ((K*Y^4)*τ)^2 ≤ P)
    (hn : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ C+x*B+x^2*(P+b*x+a*x^2)+
      9*D*τ*Y^4*x^2+D*τ^2*Y^5*|x|+V*Y^7*τ^3) :
    -(transverseMinorCost M K D G J V*τ^3*Y^16/v) ≤ C-B^2/(4*(P-margin)) := by
  have hP := hv.trans_le hvP
  let x := -B/(2*(P-margin))
  let s := Real.sqrt P
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2=P := Real.sq_sqrt hP.le
  obtain ⟨hxs,hx₁,he⟩ := transverse_test_displacement hP hmargin hB
  change x*B+x^2*(P-margin)=_ at he
  have H := hn x (hx₁ hsmall)
  have Hb : b*x^3 ≤ G*s*|x|^3 := (le_abs_self _).trans (by
    rw [abs_mul,abs_pow]; exact mul_le_mul_of_nonneg_right hb (by positivity))
  have Ha : a*x^4 ≤ D*|x|^4 := (le_abs_self _).trans (by
    rw [abs_mul,abs_pow]; exact mul_le_mul_of_nonneg_right ha (by positivity))
  have Hm := mul_le_mul_of_nonneg_right hm (sq_nonneg x)
  let err := (9*D*Y^4+J)*τ*|x|^2+G*s*|x|^3+D*|x|^4+D*τ^2*Y^5*|x|+V*Y^7*τ^3
  have H' : -(C-B^2/(4*(P-margin))) ≤ err := by
    dsimp only [err]
    rw [sq_abs]
    linarith only [H,Hb,Ha,Hm,he]
  have He := transverse_test_errors (abs_nonneg x) hs hv.le (hvP.trans_eq hs₂.symm) hvM hτ
    (hτP.trans_eq hs₂.symm) hY hK hD hG hJ hV hxs
  change v*err ≤ _ at He
  rw [neg_le]
  apply (le_div_iff₀ hv).mpr
  linarith only [mul_le_mul_of_nonneg_left H' hv.le,He]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
