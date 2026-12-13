import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalLocalFactorWiener
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalWienerSquareExtension

/-! The monic quartic of a sampled horizontal chart on its local-factor
scale. Its horizontal axis is the product of two real conjugate quadratics.
The root radius controls the entire Wiener perturbation on that axis. -/

noncomputable section

open Set Metric Polynomial
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

private def pairWiener (u : ℂ) : BidiskWiener := seriesMonomial (2,0) +
  ((-2*u.re) • seriesMonomial (1,0) + ‖u‖^2 • seriesMonomial (0,0))

private theorem pairWiener_value (u : ℂ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    wienerEval (pairWiener u) (x,0)=(x-u)*(x-conj u) := by
  let e := wienerCharacter (x,(0:ℂ)) (max_le hx (by simp))
  have hm (n : ℕ) : e (seriesMonomial (n,0))=x^n := by
    have H : e (seriesMonomial (n,0))=bidiskMonomial (n,0) (x,0) := coefficientSeriesLift_monomial ..
    simpa [bidiskMonomial] using H
  have ha : u+conj u = (2:ℂ)*u.re := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  change e (_+(_+_))=_
  rw [map_add,map_add,map_smul,map_smul,hm,hm,hm,Complex.real_smul,Complex.real_smul]
  push_cast
  linear_combination x*ha - Complex.mul_conj' u

private theorem pairWiener_close {u : ℂ} {β : ℝ} (hβ : β ≤ 1) (hu : ‖u‖ ≤ β) :
    ‖pairWiener u-seriesMonomial (2,0)‖ ≤ 3*β := by
  rw [pairWiener,add_sub_cancel_left]
  refine (norm_add_le ..).trans ?_
  simp only [norm_smul,norm_seriesMonomial,mul_one,Real.norm_eq_abs,abs_mul,abs_pow,abs_norm,
    abs_neg]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [Complex.abs_re_le_norm u,hu,mul_le_of_le_one_left (norm_nonneg u) (hu.trans hβ)]

private theorem axis_model_close {u v : ℂ} {β : ℝ} (hβ : β ≤ 1) (hu : ‖u‖ ≤ β) (hv : ‖v‖ ≤ β) :
    ‖wienerMul (pairWiener u) (pairWiener v)-seriesMonomial (4,0)‖ ≤ 15*β := by
  let U : BidiskWiener := seriesMonomial (2,0)
  have he : wienerMul U U=seriesMonomial (4,0) := by simp [U,Prod.mk_add_mk]
  have hnorm : ‖U‖=1 := norm_seriesMonomial _
  have h₁ := pairWiener_close hβ hu
  have h₂ := pairWiener_close hβ hv
  have hV : ‖pairWiener v‖ ≤ 4 := by
    have H := norm_sub_le_norm_sub_add_norm_sub (pairWiener v) U 0
    simp only [sub_zero,hnorm] at H
    change ‖pairWiener v-U‖ ≤ 3*β at h₂
    linarith
  have H : wienerMul (pairWiener u) (pairWiener v)-seriesMonomial (4,0) =
      wienerMul (pairWiener u-U) (pairWiener v) + wienerMul U (pairWiener v-U) := by
    rw [← he,map_sub,ContinuousLinearMap.sub_apply,map_sub]
    abel
  rw [H]
  have hβ₀ := (norm_nonneg _).trans hu
  have HH := (wienerMul_bound (pairWiener u-U) (pairWiener v)).trans
    (mul_le_mul h₁ hV (norm_nonneg _) (by positivity))
  have HH' := wienerMul_bound U (pairWiener v-U)
  rw [hnorm,one_mul] at HH'
  exact (norm_add_le ..).trans (by linarith)

variable {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {d : DiskCompression}

private theorem normalized_axis_value (P : HorizontalCurvatureQuartic f S d a₄) {σ : ℝ}
    (hσ : 0 < σ) (x : ℝ) :
    let c : ℂ := P.first.re
    let u := (P.first-c)/(σ:ℂ)
    let v := (P.second-c)/(σ:ℂ)
    normalizedResidual P.monicAtCenter σ (realSlice ![x,0]) =
      ((x:ℂ)-u)*((x:ℂ)-conj u)*((x:ℂ)-v)*((x:ℂ)-conj v) := by
  intro c u v
  have hs : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have H (r : ℂ) : c+(σ:ℂ)*x-r = (σ:ℂ)*((x:ℂ)-(r-c)/(σ:ℂ)) := by field_simp; ring
  have Hc (r : ℂ) : conj ((r-c)/(σ:ℂ)) = (conj r-c)/(σ:ℂ) := by simp [c]
  simp only [normalizedResidual,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,
    HorizontalCurvatureQuartic.monicAtCenter,horizontalTranslatedMonic,Pi.smul_apply,smul_eq_mul,realSlice,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Complex.ofReal_zero,mul_zero]
  rw [P.axis]
  change ((σ:ℂ)^4)⁻¹*((c+σ*x-P.first)*(c+σ*x-conj P.first)*(c+σ*x-P.second)*(c+σ*x-conj P.second))=_
  rw [H,H,H,H]
  simp only [u,v,Hc]
  field_simp <;> ring

/-- The actual sum of four factor squares has horizontal Wiener perturbation
at most fifteen times the scaled root radius. -/
theorem sampled_axis_perturbation (P : HorizontalCurvatureQuartic f S d a₄) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : β ≤ 1) (hD : P.rootRadius ≤ β*σ) (F : Fin 4 → BidiskWiener)
    (hF : ∀ x : Fin 2 → ℝ, ‖x‖ < 1 → normalizedResidual P.monicAtCenter σ (realSlice x) =
      ∑ i, (wienerEval (F i) ((x 0:ℂ),(x 1:ℂ)))^2) :
    ‖wienerAxis true (wienerSquareSum F)-seriesMonomial (4,0)‖ ≤ 15*β := by
  let c : ℂ := P.first.re
  let u := (P.first-c)/(σ:ℂ)
  let v := (P.second-c)/(σ:ℂ)
  have hu : ‖u‖ ≤ β := by
    rw [show ‖u‖=‖P.first-c‖/σ by simp [u,Complex.norm_real,Real.norm_of_nonneg hσ.le]]
    exact (div_le_iff₀ hσ).mpr ((le_max_left ..).trans hD)
  have hv : ‖v‖ ≤ β := by
    rw [show ‖v‖=‖P.second-c‖/σ by simp [v,Complex.norm_real,Real.norm_of_nonneg hσ.le]]
    exact (div_le_iff₀ hσ).mpr ((le_max_right ..).trans hD)
  let G := wienerMul (pairWiener u) (pairWiener v)
  have hEq : wienerAxis true (wienerSquareSum F)=wienerAxis true G := by
    apply axis_projection_eq_of_real
    intro x hx
    have hvec : ‖(![x,0] : Fin 2 → ℝ)‖ < 1 :=
      (pi_norm_lt_iff zero_lt_one).mpr (fun i ↦ by fin_cases i <;> simp_all)
    have hx' : ‖(x:ℂ)‖ ≤ 1 := by simpa using hx.le
    dsimp only [G]
    rw [wienerSquareSum_value _ hx' (by simp),wienerEval_mul _ _ (max_le hx' (by simp)),
      pairWiener_value _ hx',pairWiener_value _ hx']
    have H := hF ![x,0] hvec
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Complex.ofReal_zero] at H
    rw [← H,normalized_axis_value P hσ]
    dsimp only [u,v,c]
    ring
  have hmono : wienerAxis true (seriesMonomial (4,0))=seriesMonomial (4,0) := by
    simp [wienerAxis_monomial,onWienerAxis]
  rw [hEq,← hmono,← map_sub]
  exact (((wienerAxis true).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerAxis_norm true))).trans
    (axis_model_close hβ hu hv)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
