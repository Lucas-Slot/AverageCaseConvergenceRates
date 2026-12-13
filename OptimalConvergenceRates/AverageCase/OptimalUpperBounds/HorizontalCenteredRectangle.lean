import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalFiniteSquareExtension
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCurvatureGlobalSquares

/-! A finite square certificate at any bounded real horizontal center gives
squares on the entire rectangle when the scaled horizontal coefficients and
the relative transverse width are small. -/

noncomputable section

open Set Metric Polynomial Finset
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

private theorem monic_axis_close (F : BidiskWiener) (p : Fin 4 → ℂ) (hr : ∀ i, conj (p i)=p i)
    (he : ∀ x : ℝ, ‖x‖ < 1 → wienerEval F (x,0)=(quartic p).eval (x:ℂ)) :
    ‖wienerAxis true F-seriesMonomial (4,0)‖ ≤ 4*‖p‖ := by
  let s := ∑ i : Fin 4, (p i).re • seriesMonomial (i.val,0)
  let a : BidiskWiener := seriesMonomial (4,0)
  have heq : wienerAxis true F=wienerAxis true (a+s) := by
    apply axis_projection_eq_of_real
    intro x hx
    rw [he x hx]
    have hx' : ‖(x:ℂ)‖ ≤ 1 := by simpa using hx.le
    let e := wienerCharacter ((x:ℂ),(0:ℂ)) (max_le hx' (by simp))
    have hm (k : ℕ) : e (seriesMonomial (k,0))=(x:ℂ)^k := by
      have hh : e (seriesMonomial (k,0))=bidiskMonomial (k,0) (x,0) := coefficientSeriesLift_monomial ..
      simpa [bidiskMonomial] using hh
    have hp (i : Fin 4) : (((p i).re:ℝ):ℂ)=p i := Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp (hr i)])
    change (quartic p).eval (x:ℂ)=e (a+s)
    simp only [a,s,map_add,map_sum,map_smul,Complex.real_smul,hm,hp,Fin.sum_univ_four]
    simp [quartic,cubic]
    ring
  have ha : wienerAxis true a = a := by simp [a,wienerAxis_monomial,onWienerAxis]
  rw [heq,map_add,ha]
  change ‖a+wienerAxis true s-a‖ ≤ _
  rw [add_sub_cancel_left]
  refine (((wienerAxis true).le_opNorm s).trans
    (mul_le_of_le_one_left (norm_nonneg _) (wienerAxis_norm true))).trans ?_
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _i : Fin 4, ‖p‖ := sum_le_sum fun i _ ↦ by
             rw [norm_smul,norm_seriesMonomial,mul_one,Real.norm_eq_abs]
             exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm p i)
       _ = _ := by simp

theorem finite_centered_rectangle_controlled (m : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ε=(1/horizontalExtensionCost m M)/4 ∧ B=(3*horizontalExtensionCost m M)^2 ∧
      ∀ (p : ℂ → Fin 4 → ℂ) (c : ℝ) {σ : ℝ} (ρ : DiskCompression),
      |c| ≤ 1/2 → 0 < σ → σ ≤ 1 → (ρ:ℝ) ≤ ε → ‖scaledCoefficients c σ (p 0)‖ ≤ ε →
      AnalyticOnNhd ℂ p (ball 0 1) → (∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, conj (p (conj y) i)=p y i) →
      ∀ F : Fin m → BidiskWiener, (∀ i, ‖F i‖ ≤ M) →
      (∀ x : Fin 2 → ℝ, ‖x‖ < 1 → normalizedResidual (fun z : Fin 2 → ℂ ↦ horizontalTranslatedMonic p c (z 0,z 1))
        σ (realSlice x) = ∑ i, (wienerEval (F i) ((x 0:ℂ),(x 1:ℂ)))^2) →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦ horizontalMonicValue (p (((σ*(ρ:ℝ):ℝ):ℂ)*z 1)) (z 0))
        (1/4) 0 B (2+(2*m)^2) := by
  classical
  let B := horizontalExtensionCost m M
  let δ := 1/B
  have hB : 0 < B := zero_lt_one.trans_le (one_le_horizontalExtensionCost (Nat.cast_nonneg _) hM)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have H := finite_quartic_square_extension_controlled (Fin m) hM
  simp only [Fintype.card_fin] at H
  refine ⟨δ/4,(3*B)^2,by positivity,by positivity,rfl,rfl,?_⟩
  intro p c σ ρ hc hσ hσ₁ hρ hcoeff hp hr F hF hmatch
  let a (y : ℂ) := scaledCoefficients c σ (p ((σ:ℂ)*(ρ:ℂ)*y))
  obtain ⟨ha,hreal,he⟩ := centered_strip_model p c hp hr hσ hσ₁ ρ F hmatch
  have hx (x : ℝ) (hx : ‖x‖ < 1) : wienerEval (wienerSquareSum F) (x,0)=(quartic (a 0)).eval (x:ℂ) := by
    have hx' : ‖(x:ℂ)‖ < 1 := by simpa using hx
    have H := he x 0 hx' (by simp)
    rw [horizontal_thin_eval _ _ hx'.le (by simp),mul_zero] at H
    exact H
  have hax := monic_axis_close _ (a 0) (by simpa [a] using hreal 0 (by simp)) hx
  have h₀ : ‖a 0‖ ≤ δ/4 := by simpa [a] using hcoeff
  obtain ⟨q,hq,hqr,hqb,hqs⟩ := H F ρ a hF (by linarith only [hax,h₀]) (by linarith only [hρ,hδ]) ha hreal he
  let I := QuadraticFactorIndex (Fin m)
  let e := (Fintype.equivFin I).symm
  let w (y : ℂ) (k : Fin 3) (i : Fin (Fintype.card I)) := q y k (e i)
  have hcI : Fintype.card I=2+(2*m)^2 := by simp [I,QuadraticFactorIndex]; ring
  rw [← hcI]
  apply HorizontalCurvatureQuartic.rectangle_of_centered_quadratics p hc hσ hσ₁ ρ hB.le w
  · intro y hy
    exact analyticAt_pi_iff.mpr fun k ↦ analyticAt_pi_iff.mpr fun i ↦
      analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hq y hy) k) (e i)
  · intro y hy k i
    exact hqr y hy k (e i)
  · intro y hy
    apply (pi_norm_le_iff_of_nonneg hB.le).mpr
    intro k
    exact (pi_norm_le_iff_of_nonneg hB.le).mpr fun i ↦
      (norm_le_pi_norm (q y k) (e i)).trans ((norm_le_pi_norm (q y) k).trans (hqb y hy))
  · intro x y hy
    exact (e.sum_comp (fun i ↦ (q y 2 i*x^2+q y 1 i*x+q y 0 i)^2)).trans (hqs x y hy)

theorem finite_centered_rectangle (m : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ (p : ℂ → Fin 4 → ℂ) (c : ℝ) {σ : ℝ} (ρ : DiskCompression),
      |c| ≤ 1/2 → 0 < σ → σ ≤ 1 → (ρ:ℝ) ≤ ε → ‖scaledCoefficients c σ (p 0)‖ ≤ ε →
      AnalyticOnNhd ℂ p (ball 0 1) → (∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, conj (p (conj y) i)=p y i) →
      ∀ F : Fin m → BidiskWiener, (∀ i, ‖F i‖ ≤ M) →
      (∀ x : Fin 2 → ℝ, ‖x‖ < 1 → normalizedResidual (fun z : Fin 2 → ℂ ↦ horizontalTranslatedMonic p c (z 0,z 1))
        σ (realSlice x) = ∑ i, (wienerEval (F i) ((x 0:ℂ),(x 1:ℂ)))^2) →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦ horizontalMonicValue (p (((σ*(ρ:ℝ):ℝ):ℂ)*z 1)) (z 0))
        (1/4) 0 B (2+(2*m)^2) := by
  obtain ⟨ε,B,hε,hB,_,_,H⟩ := finite_centered_rectangle_controlled m hM
  exact ⟨ε,B,hε,hB,H⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
