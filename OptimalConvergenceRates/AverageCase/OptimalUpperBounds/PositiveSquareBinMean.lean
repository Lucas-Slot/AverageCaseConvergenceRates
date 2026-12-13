import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRoundAllWidths
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedPositiveSquareNeighborhood

/-! A fixed change of chart for a limiting positive quadratic square gives a
uniform all-width mean bound on a neighborhood of that square. -/

noncomputable section

open Set Metric MeasureTheory Real
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem positive_square_bin_mean (h d : ℕ) (hd : 2 ≤ d) {q : Fin 5 → ℝ} (hq : 0 < q 0)
    (hsquare : IsPositiveQuadraticSquare q) {δ c B R t H J M Q V G Z C₀ α₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hα₀ : 0 < α₀) :
    ∃ η ε V₀ C : ℝ, 0 < η ∧ 0 < ε ∧ 0 ≤ C ∧
    ∀ {l r j α : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → r ≤ l → (hj : 0 < j) →
      0 < α → α ≤ α₀ → ∀ e : ℝ, 1+j+|e| ≤ G → (r/l)/(α*j^3) ≤ ε →
      EllipticBinMajorant h d hd q η δ c B R t H J M Q V Z C₀ l r j α e V₀ C hδ hr hj := by
  obtain ⟨b,k,hk,hq'⟩ := hsquare
  let A := sqrt (4*q 0)
  have hc : 0 < 4*q 0 := by positivity
  have hA : 0 < A := sqrt_pos.mpr hc
  let G' := 1+G*k+G+G*|b|
  have hG₀ := zero_lt_one.trans_le hG
  have hG' : 1 ≤ G' := by dsimp only [G']; linarith only [mul_nonneg hG₀.le hk.le,hG₀.le,mul_nonneg hG₀.le (abs_nonneg b)]
  obtain ⟨η,ε,V₀,C,hη,hε,hC,mean⟩ := elliptic_round_all_widths h d hd (c:=c) (B:=B) hδ hR ht hH hJ hM hQ hV hG' hZ hC₀ (mul_pos hα₀ hA)
  obtain ⟨rad,hrad,adjust⟩ := round_quartic_model_neighborhood hq hk hq' hη
  refine ⟨rad,ε*(A*k^3),V₀,k*C,hrad,by positivity,mul_nonneg hk.le hC,?_⟩
  intro l r j α hl hl₁ hr hr₁ hrl hj hα hα₁ e he hs Θ _ ν _ Fset hset p hp Hframe
  have hjG : j ≤ G := by linarith only [he,abs_nonneg e]
  have heG : |e| ≤ G := by linarith only [he,hj]
  have hb : |e+j*(-b)| ≤ G+G*|b| := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos hj,abs_neg]
    exact add_le_add heG (mul_le_mul_of_nonneg_right hjG (abs_nonneg _))
  have hg : 1+j*k+|e+j*(-b)| ≤ G' := by dsimp only [G']; linarith only [mul_le_mul_of_nonneg_right hjG hk.le,hb]
  have hratio : (r/l)/((α*A)*(j*k)^3) ≤ ε := by
    calc _ = ((r/l)/(α*j^3))/(A*k^3) := by ring
         _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hs
  obtain ⟨g,hm,hvol,Hg⟩ := mean hl hl₁ hr hr₁ hrl (mul_pos hj hk) (mul_pos hα hA)
    (mul_le_mul_of_nonneg_right hα₁ hA.le) (e+j*(-b)) hg hratio ν hset p hp Hframe
  refine ⟨g,hm,hvol.trans_eq ?_,?_⟩
  · congr 2; ring
  intro v hv U hU hUz F P a ha S hPr hla hal hF hflag hnear R' V' y N hR' hV' hN hy hfail
  apply Hg v hv U hU hUz S hPr hla hal hF hflag _ hR' hV' hN hy hfail
  have hsq : (α*A)^2=α^2*(4*q 0) := by rw [mul_pow,sq_sqrt hc.le]
  rw [hsq,S.adjusted_quartic_row hr hj (sq_pos_of_pos hα) hk hc e (-b) ht]
  exact adjust _ hnear

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
