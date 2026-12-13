import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalQuadraticSquareStability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit

/-! Uniform analytic quadratic factors on transverse slices. The factors
are polynomials in the horizontal coordinate, so their identities extend
beyond the disk on which the cubics were computed. -/

noncomputable section

open Set Metric
open scoped Quaternion ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

theorem fixed_dot {ι : Type*} [Fintype ι] {a b : ι → ℂ} (ha : ∀ i, conj (a i)=a i)
    (hb : ∀ i, conj (b i)=b i) : conj (a ⬝ᵥ b) = a ⬝ᵥ b := by
  simp [dotProduct,ha,hb]

private theorem fixed_productStar {a b : Fin 4 → ℂ} (ha : ∀ i, conj (a i)=a i)
    (hb : ∀ i, conj (b i)=b i) (i : Fin 4) : conj (productStar a b i)=productStar a b i := by
  fin_cases i <;> simp [productStar_formula,ha,hb,fixed_dot ha hb]

theorem fixed_division_rows {ι : Type*} [Fintype ι] {p : Fin 4 → ℂ} {r : Fin 4 → ι → ℂ}
    (hp : ∀ k, conj (p k)=p k) (hr : ∀ k i, conj (r k i)=r k i) :
    conj (scalar p r)=scalar p r ∧ (∀ i, conj (quotientZero p r i)=quotientZero p r i) ∧
      (∀ i, conj (remainderOne p r i)=remainderOne p r i) ∧ ∀ i, conj (remainderZero p r i)=remainderZero p r i := by
  have hc : conj (leading r)=leading r := fixed_dot (hr 3) (hr 3)
  have htwo : conj (2:ℂ)=2 := map_ofNat _ _
  have hm : conj (middle p r)=middle p r := by simp [middle,hc,hp,htwo,fixed_dot (hr 3) (hr 2)]
  have he : conj (constant p r)=constant p r := by
    simp [constant,hc,hm,hp,htwo,fixed_dot (hr 2) (hr 2),fixed_dot (hr 3) (hr 1)]
  have hu : conj (linearCoeff p r)=linearCoeff p r := by simp [linearCoeff,hm,hc]
  have hv : conj (constantCoeff p r)=constantCoeff p r := by simp [constantCoeff,he,hc]
  have ht (i) : conj (quotientZero p r i)=quotientZero p r i := by simp [quotientZero,hu,hr]
  have ha (i) : conj (remainderOne p r i)=remainderOne p r i := by simp [remainderOne,ht,hv,hu,hr]
  have hb (i) : conj (remainderZero p r i)=remainderZero p r i := by simp [remainderZero,ht,hv,hr]
  have hd := fixed_dot ha ha
  exact ⟨by simp [scalar,hd,hc],ht,ha,hb⟩

private theorem fixed_coefficients {p : Fin 4 → ℂ} {r : Fin 4 → Fin 4 → ℂ}
    (hp : ∀ k, conj (p k)=p k) (hr : ∀ k i, conj (r k i)=r k i) :
    conj (scalar p r)=scalar p r ∧ ∀ k i, conj (quadraticCoefficients p r k i)=quadraticCoefficients p r k i := by
  obtain ⟨hs,ht,ha,hb⟩ := fixed_division_rows hp hr
  have hd := fixed_dot ha ha
  refine ⟨hs,?_⟩
  intro k i
  fin_cases k
  · change conj (productStar (quotientZero p r) (remainderZero p r) i +
      (Pi.single 0 (remainderOne p r ⬝ᵥ remainderOne p r) : Fin 4 → ℂ) i) = _
    rw [map_add,fixed_productStar ht hb]
    by_cases hi : i=0 <;> simp [quadraticCoefficients,Pi.single_apply,hi,hd]
  · change conj (productStar (r 3) (remainderZero p r) i+productStar (quotientZero p r) (remainderOne p r) i) = _
    rw [map_add,fixed_productStar (hr 3) hb,fixed_productStar ht ha]
    rfl
  · exact fixed_productStar (hr 3) ha i

/-- Normalize a holomorphic family of quadratic square coefficients throughout
the transverse disk using the square root of one common scalar. -/
theorem normalize_quadratic_slices {ι : Type*} [Fintype ι] {T B : ℝ} (hT : 1 ≤ T)
    (s : ℂ → ℂ) (w : ℂ → Fin 3 → ι → ℂ) (p : ℂ → Fin 4 → ℂ)
    (hs : AnalyticOnNhd ℂ s (ball 0 1)) (hw : AnalyticOnNhd ℂ w (ball 0 1))
    (hreal : ∀ y : ℝ, ‖y‖ < 1 → conj (s y)=s y ∧ ∀ k i, conj (w y k i)=w y k i)
    (hc : ∀ y : ℂ, ‖y‖ < 1 → ‖w y‖ ≤ B ∧ ‖s y-(T:ℂ)‖ < T/2)
    (he : ∀ x y : ℂ, ‖y‖ < 1 → ∑ i, (w y 2 i*x^2+w y 1 i*x+w y 0 i)^2 = s y*(quartic (p y)).eval x) :
    ∃ q : ℂ → Fin 3 → ι → ℂ, AnalyticOnNhd ℂ q (ball 0 1) ∧
      (∀ y : ℝ, ‖y‖ < 1 → ∀ k i, (q y k i).im=0) ∧
      (∀ y : ℂ, ‖y‖ < 1 → ‖q y‖ ≤ 2*B) ∧
      ∀ x y : ℂ, ‖y‖ < 1 → ∑ i, (q y 2 i*x^2+q y 1 i*x+q y 0 i)^2 = (quartic (p y)).eval x := by
  have hpos (y : ℂ) (hy : y ∈ ball 0 1) : 0 < (s y).re := by
    have H := (abs_le.mp (Complex.abs_re_le_norm (s y-(T:ℂ)))).1
    simp only [Complex.sub_re,Complex.ofReal_re] at H
    linarith [(hc y (mem_ball_zero_iff.mp hy)).2]
  obtain ⟨g,hg,hg₂,hgN,hgR⟩ := analytic_sqrt_unit hs hpos
  have hlow {y : ℂ} (hy : ‖y‖ < 1) : 1/2 ≤ ‖g y‖ := by
    have h := norm_le_norm_sub_add (T:ℂ) (s y)
    rw [Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hT),norm_sub_rev] at h
    have hh := hgN y (mem_ball_zero_iff.mpr hy)
    nlinarith [(hc y hy).2,norm_nonneg (g y)]
  have hne {y : ℂ} (hy : ‖y‖ < 1) : g y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hlow hy))
  let q (y : ℂ) := (g y)⁻¹ • w y
  refine ⟨q,?_,?_,?_,?_⟩
  · intro y hy
    exact ((hg y hy).inv (hne (mem_ball_zero_iff.mp hy))).smul (hw y hy)
  · intro y hy k i
    have hy' : ‖(y:ℂ)‖ < 1 := by simpa using hy
    obtain ⟨h₁,h₂⟩ := hreal y hy
    have hg' := hgR y (mem_ball_zero_iff.mpr hy') (Complex.conj_eq_iff_im.mp h₁)
    apply Complex.conj_eq_iff_im.mp
    change conj ((g y)⁻¹*w y k i)=(g y)⁻¹*w y k i
    rw [map_mul,map_inv₀,Complex.conj_eq_iff_im.mpr hg',h₂ k i]
  · intro y hy
    rw [show ‖q y‖ = ‖g y‖⁻¹*‖w y‖ by simp [q,norm_smul]]
    apply mul_le_mul _ (hc y hy).1 (norm_nonneg _) (by norm_num)
    apply (inv_le_comm₀ (norm_pos_iff.mpr (hne hy)) (by norm_num : (0:ℝ)<2)).mpr
    linarith [hlow hy]
  · intro x y hy
    have h (i : ι) : (q y 2 i*x^2+q y 1 i*x+q y 0 i)^2 =
        ((g y)⁻¹)^2*(w y 2 i*x^2+w y 1 i*x+w y 0 i)^2 := by simp [q]; ring
    simp_rw [h]
    rw [← Finset.mul_sum,he x y hy,←hg₂ y (mem_ball_zero_iff.mpr hy),←mul_assoc,
      inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (hne hy)),one_mul]

/-- Every slice satisfying the coefficient bounds has four real-on-real
quadratic square factors, uniformly bounded in coefficient norm throughout
the transverse disk. The identity holds for every complex horizontal point. -/
theorem quadratic_slice_factors (M : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ (z : ℂ → Coefficients), AnalyticOnNhd ℂ z (ball 0 1) →
      (∀ y : ℝ, ‖y‖ < 1 → (∀ k, conj ((z y).1 k)=(z y).1 k) ∧
        ∀ k i, conj ((z y).2 k i)=(z y).2 k i) →
      (∀ y : ℂ, ‖y‖ < 1 → ‖z y‖ ≤ M ∧ κ ≤ ‖leading (z y).2‖ ∧
        cancellationDefect (z y) ≤ ε ∧ quartic (z y).1 ∣ Quaternion.normSq (cubicVector (z y).2)) →
      ∃ q : ℂ → Fin 3 → Fin 4 → ℂ, AnalyticOnNhd ℂ q (ball 0 1) ∧
        (∀ y : ℝ, ‖y‖ < 1 → ∀ k i, (q y k i).im=0) ∧
        (∀ y : ℂ, ‖y‖ < 1 → ‖q y‖ ≤ B) ∧
        ∀ x y : ℂ, ‖y‖ < 1 → ∑ i, (q y 2 i*x^2+q y 1 i*x+q y 0 i)^2 = (quartic (z y).1).eval x := by
  obtain ⟨ε,B,hε,hB,hstab⟩ := uniform_quadratic_square_stability M hκ
  refine ⟨ε,2*B,hε,by positivity,?_⟩
  intro z hz hreal hdata
  let s (y : ℂ) := scalar (z y).1 (z y).2
  let w (y : ℂ) := quadraticCoefficients (z y).1 (z y).2
  have hn {y : ℂ} (hy : ‖y‖ < 1) : leading (z y).2 ≠ 0 :=
    norm_pos_iff.mp (hκ.trans_le (hdata y hy).2.1)
  have hc {y : ℂ} (hy : ‖y‖ < 1) : ‖w y‖ ≤ B ∧ ‖s y-1‖ < 1/2 := by
    obtain ⟨h₁,h₂,h₃,_⟩ := hdata y hy
    exact ⟨(hstab _ h₁ h₂).1,(hstab _ h₁ h₂).2 h₃⟩
  have hs : AnalyticOnNhd ℂ s (ball 0 1) := fun y hy ↦
    (quadraticCoefficients_analytic (hn (mem_ball_zero_iff.mp hy))).1.comp (hz _ hy)
  have hw : AnalyticOnNhd ℂ w (ball 0 1) := fun y hy ↦
    (quadraticCoefficients_analytic (hn (mem_ball_zero_iff.mp hy))).2.comp (hz _ hy)
  apply normalize_quadratic_slices (T := 1) le_rfl s w (fun y ↦ (z y).1) hs hw
  · intro y hy
    exact fixed_coefficients (hreal y hy).1 (hreal y hy).2
  · intro y hy
    simpa only [Complex.ofReal_one] using hc hy
  · intro x y hy
    exact quadraticCoefficients_square (hdata y hy).2.2.2 (hn hy) x

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
