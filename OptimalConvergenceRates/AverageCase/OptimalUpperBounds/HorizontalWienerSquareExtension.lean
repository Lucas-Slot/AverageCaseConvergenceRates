import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalFourfoldChoice
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalQuadraticSliceFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryTaylorRows

/-! Extension of bounded Wiener square factors of a monic quartic to four
quadratic polynomials in the horizontal variable. All constants are uniform
over the original factors and the transverse compression. -/

noncomputable section

open Set Metric Polynomial
open scoped ComplexConjugate Quaternion
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

private theorem cubic_coeff (p : Fin 4 → ℂ) (i : Fin 4) : (cubic p).coeff i=p i := by
  fin_cases i <;> simp [cubic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

private theorem cubic_coeff_norm {p : Fin 4 → ℂ} {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ x : ℂ, ‖x‖ < 1 → ‖(cubic p).eval x‖ ≤ E) : ‖p‖ ≤ 8*E := by
  have H := circle_coefficient_bound ((cubic p).comp (C (1/2)*X)) hE (by
    intro x hx
    rw [eval_comp,eval_mul,eval_C,eval_X]
    exact h _ (by rw [norm_mul,hx]; norm_num))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hh := H i
  rw [comp_C_mul_X_coeff,cubic_coeff,norm_mul,norm_pow] at hh
  norm_num at hh
  fin_cases i <;> norm_num at hh ⊢ <;> linarith

def wienerDivisionCost (m M : ℝ) : ℝ :=
  let n := 1+m*M^2
  1+512*n+(2*n+1)*M

/-- Horizontal division gives uniformly small errors in all cubic rows of a
finite Wiener square vector, with one set of real axis moments for every slice. -/
theorem finite_wiener_cubic_data_controlled (ι : Type*) [Fintype ι] {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ δ > 0, δ=η/wienerDivisionCost (Fintype.card ι) M ∧ ∀ (F : ι → BidiskWiener) (ρ : DiskCompression) (p : ℂ → Fin 4 → ℂ),
      (∀ i, ‖F i‖ ≤ M) → ‖wienerAxis true (wienerSquareSum F)-seriesMonomial (4,0)‖ ≤ δ → (ρ:ℝ) ≤ δ →
      (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → wienerEval (wienerThin true ρ (wienerSquareSum F)) (x,y) =
        (quartic (p y)).eval x) →
      ∃ r : ℂ → Fin 4 → ι → ℂ, AnalyticOnNhd ℂ r (ball 0 1) ∧
        (∀ y k i, conj (r (conj y) k i)=r y k i) ∧
        (∀ y : ℂ, ‖y‖ < 1 → quartic (p y) ∣ ∑ i, (cubic (fun k ↦ r y k i))^2) ∧
        ∀ y : ℂ, ‖y‖ < 1 → axisMomentError (axisJets F)+‖(p y,r y)-referenceData (axisJets F)‖ ≤ η := by
  let N := 1+(Fintype.card ι : ℝ)*M^2
  let D := 1+512*N+(2*N+1)*M
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let δ := η/D
  have hδ : 0 < δ := div_pos hη hD
  have hpay : δ*D=η := div_mul_cancel₀ η hD.ne'
  have hsmall : δ*(512*N) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (show 512*N ≤ D by dsimp [D]; nlinarith [mul_nonneg (by positivity : 0 ≤ 2*N+1) hM])
      hδ.le).trans (hpay ▸ hη₁)
  refine ⟨δ,hδ,rfl,?_⟩
  intro F ρ p hF haxis hρ hpoly
  let A := wienerSquareSum F
  let E := wienerThin true ρ A-seriesMonomial (4,0)
  have he : ‖E‖ ≤ δ*N := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (wienerAxis true A) _).trans ?_
    have ht := (wienerThin_off_axis true ρ A).trans (mul_le_mul hρ (wienerSquareSum_norm_card F hF)
      (norm_nonneg A) hδ.le)
    exact (add_le_add ht haxis).trans_eq (by dsimp only [N]; ring)
  have he' : ‖E‖ ≤ 1/4 := by nlinarith only [he,hsmall]
  have hsmall' : 8*‖E‖ ≤ 1/64 := by nlinarith only [he,hsmall]
  have hPE (x y : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
      wienerEval (seriesMonomial (4,0)+E) (x,y) = (quartic (p y)).eval x := by
    rw [show seriesMonomial (4,0)+E=wienerThin true ρ A by dsimp only [E]; abel]
    exact hpoly x y hx hy
  have hpn {y : ℂ} (hy : ‖y‖ < 1) : ‖p y‖ ≤ 8*‖E‖ := by
    apply cubic_coeff_norm (norm_nonneg _)
    intro x hx
    let e := wienerCharacter (x,y) (max_le hx.le hy.le)
    have hmono : e (seriesMonomial (4,0)) = x^4 := by
      have h : e (seriesMonomial (4,0))=bidiskMonomial (4,0) (x,y) := coefficientSeriesLift_monomial ..
      simpa [bidiskMonomial] using h
    have H := hPE x y hx hy
    change e (_+E)=_ at H
    rw [map_add,hmono,quartic,eval_add,eval_pow,eval_X,add_right_inj] at H
    rw [← H]
    exact wienerEval_norm _ (max_le hx.le hy.le)
  obtain ⟨r,har,hrs,hnear,hdiv⟩ := finite_cubic_factor_data E F ρ p he'
    (fun y hy i ↦ (norm_le_pi_norm _ i).trans ((hpn hy).trans hsmall')) hPE (by
      intro x y hx hy
      have hx' : ‖(x:ℂ)‖ < 1 := by simpa using hx
      have hy' : ‖(y:ℂ)‖ < 1 := by simpa using hy
      have hyv : ‖(ρ:ℂ)*(y:ℂ)‖ ≤ 1 := by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ρ.property.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ρ.property.2).trans hy'.le
      rw [← hpoly _ _ hx' hy',horizontal_thin_eval _ _ hx'.le hy'.le,wienerSquareSum_value _ hx'.le hyv])
  let g := axisJets F
  let z (y : ℂ) : FiniteCoefficients ι := (p y,r y)
  have hbudget (y : ℂ) (hy : ‖y‖ < 1) : axisMomentError g + ‖z y-referenceData g‖ ≤ η := by
    have hm := (axisMomentError_le F).trans haxis
    have hR : ‖r y-(referenceData g).2‖ ≤ (2*‖E‖+(ρ:ℝ))*M := by
      have hpositive : 0 ≤ 2*‖E‖+(ρ:ℝ) := by have := ρ.property.1; positivity
      have hnon := mul_nonneg hpositive hM
      apply (pi_norm_le_iff_of_nonneg hnon).mpr
      intro k
      apply (pi_norm_le_iff_of_nonneg hnon).mpr
      intro i
      have h := (hnear y hy.le k i).trans (mul_le_mul_of_nonneg_left (hF i) hpositive)
      rw [rowValue_zero] at h
      exact h
    have hdiff : ‖z y-referenceData g‖ ≤ 8*‖E‖+(2*‖E‖+(ρ:ℝ))*M := by
      have hh := ρ.property.1
      apply max_le
      · change ‖p y-0‖ ≤ _
        rw [sub_zero]
        exact (hpn hy).trans (le_add_of_nonneg_right (by positivity))
      · exact hR.trans (le_add_of_nonneg_left (by positivity))
    have hcross := mul_le_mul_of_nonneg_right (show 2*‖E‖+(ρ:ℝ) ≤ δ*(2*N+1) by linarith) hM
    have hs : δ*(1+8*N+(2*N+1)*M) ≤ η := by
      rw [← hpay]
      exact mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) hδ.le
    nlinarith only [hm,hdiff,hcross,he,hs]
  exact ⟨r,har,hrs,hdiv,hbudget⟩

theorem finite_wiener_cubic_data (ι : Type*) [Fintype ι] {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ δ > 0, ∀ (F : ι → BidiskWiener) (ρ : DiskCompression) (p : ℂ → Fin 4 → ℂ),
      (∀ i, ‖F i‖ ≤ M) → ‖wienerAxis true (wienerSquareSum F)-seriesMonomial (4,0)‖ ≤ δ → (ρ:ℝ) ≤ δ →
      (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → wienerEval (wienerThin true ρ (wienerSquareSum F)) (x,y) =
        (quartic (p y)).eval x) →
      ∃ r : ℂ → Fin 4 → ι → ℂ, AnalyticOnNhd ℂ r (ball 0 1) ∧
        (∀ y k i, conj (r (conj y) k i)=r y k i) ∧
        (∀ y : ℂ, ‖y‖ < 1 → quartic (p y) ∣ ∑ i, (cubic (fun k ↦ r y k i))^2) ∧
        ∀ y : ℂ, ‖y‖ < 1 → axisMomentError (axisJets F)+‖(p y,r y)-referenceData (axisJets F)‖ ≤ η := by
  obtain ⟨δ,hδ,_,H⟩ := finite_wiener_cubic_data_controlled ι hM hη hη₁
  exact ⟨δ,hδ,H⟩

/-- Only the size of the original four factors enters the tolerance, the
bound on the resulting coefficients, and the allowed transverse width. -/
theorem thin_quartic_square_extension {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ (F : Fin 4 → BidiskWiener) (ρ : DiskCompression)
      (p : ℂ → Fin 4 → ℂ), (∀ i, ‖F i‖ ≤ M) →
      ‖wienerAxis true (wienerSquareSum F)-seriesMonomial (4,0)‖ ≤ δ → (ρ:ℝ) ≤ δ →
      AnalyticOnNhd ℂ p (ball 0 1) → (∀ y : ℝ, ‖y‖ < 1 → ∀ k, conj (p y k)=p y k) →
      (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → wienerEval (wienerThin true ρ (wienerSquareSum F)) (x,y) =
        (quartic (p y)).eval x) →
      ∃ q : ℂ → Fin 3 → Fin 4 → ℂ, AnalyticOnNhd ℂ q (ball 0 1) ∧
        (∀ y : ℝ, ‖y‖ < 1 → ∀ k i, (q y k i).im=0) ∧
        (∀ y : ℂ, ‖y‖ < 1 → ‖q y‖ ≤ B) ∧
        ∀ x y : ℂ, ‖y‖ < 1 → ∑ i, (q y 2 i*x^2+q y 1 i*x+q y 0 i)^2 = (quartic (p y)).eval x := by
  obtain ⟨L,hL,H⟩ := uniform_fourfold_choice hM
  obtain ⟨ε,B,hε,hB,hfactors⟩ := quadratic_slice_factors L (by norm_num : (0:ℝ)<1/8)
  obtain ⟨η,hη,hη₁,hchoice⟩ := H hε
  obtain ⟨δ,hδ,HH⟩ := finite_wiener_cubic_data (Fin 4) hM hη hη₁
  refine ⟨δ,B,hδ,hB,?_⟩
  intro F ρ p hF haxis hρ hp hr hpoly
  obtain ⟨r,har,hrs,hdiv,hbudget⟩ := HH F ρ p hF haxis hρ hpoly
  obtain ⟨e,helect⟩ := hchoice (axisJets F) (axisJets_norm F hM hF)
  let z (y : ℂ) : Coefficients := (p y,r y)
  apply hfactors (fun y ↦ selectedData e (z y))
  · exact fun y hy ↦ (selectedData_analytic e (z y)).comp ((hp y hy).prod (har y hy))
  · intro y hy
    have hs (k i : Fin 4) : star (r y k i)=r y k i := by simpa using hrs (y:ℂ) k i
    exact ⟨hr _ hy,fixed_chosenRows e (p y) (r y) (hr _ hy) hs⟩
  · intro y hy
    obtain ⟨h₁,h₂,h₃⟩ := helect (z y) (hbudget y hy)
    have hd : quartic (p y) ∣ Quaternion.normSq (cubicVector (r y)) := by
      rw [cubicVector_normSq_sum]
      exact hdiv y hy
    exact ⟨h₁,h₂,h₃,quartic_dvd_chosenRows e hd⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
