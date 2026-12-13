import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalAxisMomentBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalFiniteQuadraticFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CutoffPolynomialBounds

/-! Polynomial stability of the horizontal cubic division. The estimates track
the number of rows and the inverse of the leading coefficient. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

theorem norm_dot_sub_dot_le_card {ι K : Type*} [Fintype ι] [NormedField K] (a b c d : ι → K) :
    ‖a ⬝ᵥ b-c ⬝ᵥ d‖ ≤ (Fintype.card ι : ℝ)*(‖a-c‖*‖b‖+‖c‖*‖b-d‖) := by
  have he : a ⬝ᵥ b-c ⬝ᵥ d = (a-c) ⬝ᵥ b+c ⬝ᵥ (b-d) := by
    simp only [dotProduct,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
    abel
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add (norm_dot_le_card_sup ..) (norm_dot_le_card_sup ..)).trans_eq (by ring))

private theorem norm_minorProducts {ι : Type*} [Fintype ι] (a b : ι → ℂ) {T : ℝ}
    (hT : 2 ≤ T) (hc : (Fintype.card ι : ℝ) ≤ T) : ‖minorProducts a b‖ ≤ T*‖a‖*‖b‖ := by
  have ht : 0 ≤ T := by linarith
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  cases i with
  | inl i =>
    exact (norm_dot_le_card_sup ..).trans (by gcongr)
  | inr ij =>
    apply (norm_sub_le ..).trans
    simp only [norm_mul]
    have h (i j : ι) := mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b j) (norm_nonneg _) (norm_nonneg _)
    have htwo := mul_le_mul_of_nonneg_right hT (mul_nonneg (norm_nonneg a) (norm_nonneg b))
    linarith only [h ij.1 ij.2,h ij.2 ij.1,htwo] <;> ring_nf at *

private theorem norm_finiteQuadraticCoefficients {ι : Type*} [Fintype ι]
    (p : Fin 4 → ℂ) (r : Fin 4 → ι → ℂ) {T V : ℝ} (hT : 2 ≤ T) (hc : (Fintype.card ι : ℝ) ≤ T)
    (hV : 0 ≤ V) (hs : ‖r 3‖ ≤ V) (ht : ‖quotientZero p r‖ ≤ V)
    (ha : ‖remainderOne p r‖ ≤ V) (hb : ‖remainderZero p r‖ ≤ V) :
    ‖finiteQuadraticCoefficients p r‖ ≤ 2*(T*V^2) := by
  have hT₀ : 0 ≤ T := by linarith
  have hm {a b : ι → ℂ} (ha : ‖a‖ ≤ V) (hb : ‖b‖ ≤ V) : ‖minorProducts a b‖ ≤ T*V^2 :=
    (norm_minorProducts a b hT hc).trans (by rw [sq,← mul_assoc]; gcongr)
  have hn : ‖minorScalars (ι := ι) ((remainderOne p r) ⬝ᵥ (remainderOne p r))‖ ≤ T*V^2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    cases i with
    | inl i => exact (norm_dot_le_card_sup ..).trans (by rw [sq,← mul_assoc]; gcongr)
    | inr i => simpa only [minorScalars,Sum.elim_inr,Pi.zero_apply,norm_zero] using (show 0 ≤ T*V^2 by positivity)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  fin_cases k
  · exact (norm_add_le ..).trans ((add_le_add (hm ht hb) hn).trans_eq (by ring))
  · exact (norm_add_le ..).trans ((add_le_add (hm hs hb) (hm ht ha)).trans_eq (by ring))
  · exact (hm hs ha).trans (by linarith only [mul_nonneg hT₀ (sq_nonneg V)])

def horizontalDivisionCost (T : ℝ) : ℝ :=
  let m := 2+T^3
  let c := 1+2*T^2+m+T^3
  let u := m*T
  let v := (1+c)*T
  let q := T+u*T
  let e := 1+c*T*T+u*q
  let P := T^2+e
  let V := 1+T+q+P+(T+v*q)
  1+2*(T*V^2)+T^4*e*(P+T^2)

theorem horizontal_division_cost_polynomial {ι : Type*} {N : ι → ℕ} {T : ι → ℝ}
    (hT : CutoffPolynomialBound N T) : CutoffPolynomialBound N (fun i ↦ horizontalDivisionCost (T i)) := by
  dsimp only [horizontalDivisionCost]
  repeat' first | exact hT | apply CutoffPolynomialBound.const | apply CutoffPolynomialBound.add |
    apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.pow

theorem one_le_horizontalDivisionCost {T : ℝ} (hT : 0 ≤ T) : 1 ≤ horizontalDivisionCost T := by
  dsimp only [horizontalDivisionCost]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem quantitative_division_rows {ι : Type*} [Fintype ι] (z : FiniteCoefficients ι) {T δ : ℝ}
    (hT : 2 ≤ T) (hc : (Fintype.card ι : ℝ) ≤ T) (hz : ‖z‖ ≤ T)
    (hκ : 1/2 ≤ ‖leading z.2‖) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hdef : cancellationDefect z ≤ δ) :
    ‖finiteQuadraticCoefficients z.1 z.2‖ ≤ horizontalDivisionCost T ∧
      ‖scalar z.1 z.2-1‖ ≤ horizontalDivisionCost T*δ := by
  let p := z.1
  let r := z.2
  let lead := leading r
  let m := 2+T^3
  let c := 1+2*T^2+m+T^3
  let u := m*T
  let v := (1+c)*T
  let q := T+u*T
  let e := 1+c*T*T+u*q
  let P := T^2+e
  let V := 1+T+q+P+(T+v*q)
  have hT₀ : 0 ≤ T := by linarith
  have hm₀ : 0 ≤ m := by dsimp only [m]; positivity
  have hc₀ : 0 ≤ c := by dsimp only [c]; positivity
  have hu₀ : 0 ≤ u := mul_nonneg hm₀ hT₀
  have hv₀ : 0 ≤ v := by dsimp only [v]; positivity
  have hq₀ : 0 ≤ q := by dsimp only [q]; positivity
  have he₀ : 0 ≤ e := by dsimp only [e]; positivity
  have hP₀ : 0 ≤ P := by dsimp only [P]; positivity
  have hV₀ : 0 ≤ V := by dsimp only [V]; positivity
  have hr (k : Fin 4) : ‖r k‖ ≤ T := (norm_le_pi_norm r k).trans ((le_max_right ..).trans hz)
  have hzdef : ‖p‖+‖r 1‖+‖r 2 ⬝ᵥ r 2-1‖+‖r 3 ⬝ᵥ r 2‖ ≤ δ := hdef
  obtain ⟨hpδ,h₁,h₂,h₃⟩ : ‖p‖ ≤ δ ∧ ‖r 1‖ ≤ δ ∧ ‖r 2 ⬝ᵥ r 2-1‖ ≤ δ ∧ ‖r 3 ⬝ᵥ r 2‖ ≤ δ := by
    have := norm_nonneg p
    have := norm_nonneg (r 1)
    have := norm_nonneg (r 2 ⬝ᵥ r 2-1)
    have := norm_nonneg (r 3 ⬝ᵥ r 2)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hp (k) := (norm_le_pi_norm p k).trans hpδ
  have hlead : ‖lead‖ ≤ T^3 := (norm_dot_le_card_sup ..).trans (by
    calc _ ≤ T*T*T := by gcongr <;> exact hr 3
         _ = _ := by ring)
  have hleadne : lead ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hκ)
  have hinv : ‖lead⁻¹‖ ≤ T := by
    rw [norm_inv,inv_le_comm₀ (norm_pos_iff.mpr hleadne) (by linarith)]
    exact (inv_anti₀ (by norm_num : (0 : ℝ)<2) hT).trans (by convert hκ using 1 <;> norm_num)
  have hmid : ‖middle p r‖ ≤ m*δ := by
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_mul,show ‖(2 : ℂ)‖ = 2 by norm_num]
    change 2*‖r 3 ⬝ᵥ r 2‖+‖lead‖*‖p 3‖ ≤ _
    exact (add_le_add (mul_le_mul_of_nonneg_left h₃ (by norm_num)) (mul_le_mul hlead (hp 3) (norm_nonneg _) (by positivity))).trans_eq (by dsimp only [m]; ring)
  have hcst : ‖constant p r-1‖ ≤ c*δ := by
    have heq : constant p r-1 = (r 2 ⬝ᵥ r 2-1)+2*(r 3 ⬝ᵥ r 1)-middle p r*p 3-lead*p 2 := by
      dsimp only [constant,lead]; ring
    rw [heq]
    apply (norm_sub_le ..).trans
    apply (add_le_add (norm_sub_le ..) le_rfl).trans
    apply (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans
    simp only [norm_mul,show ‖(2 : ℂ)‖=2 by norm_num]
    have hdot : ‖r 3 ⬝ᵥ r 1‖ ≤ T^2*δ := (norm_dot_le_card_sup ..).trans (by rw [sq]; gcongr <;> exact hr 3)
    calc
      _ ≤ δ+2*(T^2*δ)+(m*δ)*1+T^3*δ := by
        gcongr <;> first | exact h₂ | exact hdot | exact hmid | exact (hp 3).trans hδ₁ | exact hlead | exact hp 2
      _ = _ := by dsimp only [c]; ring
  have hlin : ‖linearCoeff p r‖ ≤ u*δ := by
    rw [linearCoeff,div_eq_mul_inv,norm_mul]
    exact (mul_le_mul hmid hinv (norm_nonneg _) (mul_nonneg hm₀ hδ)).trans_eq (by dsimp only [u]; ring)
  have hlin' := hlin.trans (mul_le_of_le_one_right hu₀ hδ₁)
  have hconst : ‖constantCoeff p r-lead⁻¹‖ ≤ c*T*δ := by
    rw [show constantCoeff p r-lead⁻¹ = (constant p r-1)*lead⁻¹ by dsimp only [constantCoeff,div_eq_mul_inv,lead]; ring,norm_mul]
    exact (mul_le_mul hcst hinv (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hconst' : ‖constantCoeff p r‖ ≤ v := by
    have hh := norm_le_norm_sub_add (constantCoeff p r) lead⁻¹
    exact hh.trans ((add_le_add (hconst.trans (mul_le_of_le_one_right (mul_nonneg hc₀ hT₀) hδ₁)) hinv).trans_eq (by dsimp only [v]; ring))
  have hquot : ‖quotientZero p r‖ ≤ q := by
    apply (norm_sub_le ..).trans
    rw [norm_smul]
    exact add_le_add (hr 2) (mul_le_mul hlin' (hr 3) (norm_nonneg _) hu₀)
  let a := remainderOne p r
  let a₀ := (-lead⁻¹) • r 3
  have ha₀ : ‖a₀‖ ≤ T^2 := by
    rw [show ‖a₀‖ = ‖lead⁻¹‖*‖r 3‖ by simp [a₀,norm_smul],sq]
    exact mul_le_mul hinv (hr 3) (norm_nonneg _) hT₀
  have haerr : ‖a-a₀‖ ≤ e*δ := by
    have heq : a-a₀ = r 1-(constantCoeff p r-lead⁻¹) • r 3-linearCoeff p r • quotientZero p r := by
      dsimp only [a,a₀,remainderOne]; rw [sub_smul,neg_smul]; abel
    rw [heq]
    apply (norm_sub_le ..).trans
    apply (add_le_add (norm_sub_le ..) le_rfl).trans
    simp only [norm_smul]
    calc
      _ ≤ δ+(c*T*δ)*T+(u*δ)*q := by gcongr <;> first | exact h₁ | exact hconst | exact hr 3 | exact hlin | exact hquot
      _ = _ := by dsimp only [e]; ring
  have ha : ‖a‖ ≤ P := (norm_le_norm_sub_add a a₀).trans (by
    calc _ ≤ e+T^2 := add_le_add (haerr.trans (mul_le_of_le_one_right he₀ hδ₁)) ha₀
         _ = _ := by dsimp only [P]; ring)
  have hb : ‖remainderZero p r‖ ≤ T+v*q := by
    apply (norm_sub_le ..).trans
    rw [norm_smul]
    exact add_le_add (hr 0) (mul_le_mul hconst' hquot (norm_nonneg _) hv₀)
  obtain ⟨hsV,hqV,hpV,hbV⟩ : T ≤ V ∧ q ≤ V ∧ P ≤ V ∧ T+v*q ≤ V := by
    dsimp only [V]
    have := mul_nonneg hv₀ hq₀
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hw := norm_finiteQuadraticCoefficients p r hT hc hV₀ ((hr 3).trans hsV) (hquot.trans hqV)
    (ha.trans hpV) (hb.trans hbV)
  have hbase : (a₀ ⬝ᵥ a₀)*lead=1 := by
    dsimp only [a₀]
    rw [smul_dotProduct,dotProduct_smul]
    change -lead⁻¹*(-lead⁻¹*lead)*lead=1
    field_simp
  have hsc : ‖scalar p r-1‖ ≤ T^4*e*(P+T^2)*δ := by
    rw [show scalar p r-1 = (a ⬝ᵥ a-a₀ ⬝ᵥ a₀)*lead by rw [sub_mul,hbase]; rfl,norm_mul]
    apply (mul_le_mul_of_nonneg_right (norm_dot_sub_dot_le_card ..) (norm_nonneg _)).trans
    calc
      _ ≤ (T*((e*δ)*P+T^2*(e*δ)))*T^3 := by gcongr
      _ = _ := by ring
  change _ ≤ 1+2*(T*V^2)+T^4*e*(P+T^2) ∧ _ ≤ (1+2*(T*V^2)+T^4*e*(P+T^2))*δ
  refine ⟨hw.trans (by linarith only [show 0 ≤ T^4*e*(P+T^2) by positivity]),?_⟩
  exact hsc.trans (mul_le_mul_of_nonneg_right (by linarith only [mul_nonneg hT₀ (sq_nonneg V)]) hδ)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
