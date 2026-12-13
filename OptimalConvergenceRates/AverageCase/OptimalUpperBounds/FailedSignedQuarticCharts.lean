import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AboveFloorQuarticBins
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSquarefreeNeighborhood

/-! Above the width floor, only neighborhoods of quartics with a real zero or of
squares of positive quadratics can contribute to the sampled failure integral. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def HasUnitQuarticZero (q : Fin 5 → ℝ) : Prop :=
  ∃ e : Fin 2 → ℝ, e 0^2+e 1^2 = 1 ∧ binaryQuarticValue q (e 0) (e 1) = 0

def IsPositiveQuadraticSquare (q : Fin 5 → ℝ) : Prop :=
  ∃ b k : ℝ, 0 < k ∧ ∀ x y, binaryQuarticValue q x y = q 0*((x+b*y)^2+(k*y)^2)^2

def RealRootOrPositiveSquare (q : Fin 5 → ℝ) : Prop := HasUnitQuarticZero q ∨ IsPositiveQuadraticSquare q

theorem signed_parent_factor_bound {a δ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    (2/(δ^2*a^4))⁻¹ ≤ δ^2/2 := by
  rw [inv_div]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ ha.le ha₁)) (by norm_num)

/-- Bounding the two descaling factors together keeps the physical amplitude uniform as a tends to zero. -/
theorem signed_parent_amplitude_bound {a δ r A A₀ D V₀ H : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 < r) (hr₁ : r ≤ 1) (hA : 0 < A) (hA₀ : A ≤ A₀)
    (hD : 0 ≤ D) (hV₀ : 0 ≤ V₀) :
    (2/(δ^2*a^4))⁻¹ * max (max D ((a^4/(A*r^4))⁻¹*V₀)) (2*H^2) ≤
      (δ^2/2)*max (max D (A₀*V₀)) (2*H^2) := by
  have hk : 0 ≤ (2/(δ^2*a^4))⁻¹ := by positivity
  have hs : 0 ≤ δ^2/2 := by positivity
  have hscale := signed_parent_factor_bound (δ := δ) ha ha₁
  simp only [mul_max_of_nonneg _ _ hk, mul_max_of_nonneg _ _ hs]
  apply max_le_max _ (mul_le_mul_of_nonneg_right hscale (by positivity))
  apply max_le_max (mul_le_mul_of_nonneg_right hscale hD)
  calc
    _ = (δ^2/2)*((A*r^4)*V₀) := by rw [inv_div,inv_div]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hA.le (pow_le_one₀ hr.le hr₁)).trans hA₀) hV₀) hs

private theorem resolved_ratio {C ε β : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hβ : β ≤ 1/(C/ε)) : C*β ≤ ε := by
  calc C*β ≤ C*(1/(C/ε)) := mul_le_mul_of_nonneg_left hβ hC.le
       _ = ε := by field_simp

private theorem local_failed_signed_chart {p : Fin 5 → ℝ} (hp : p ∈ quarticNonfloorSet)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue p x y) {M t Q G Z A₀ δ B H : ℝ}
    (hM : 0 ≤ M) (ht : 0 < t) (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hδ : 0 < δ)
    (W : Set (Fin 5 → ℝ)) (hW : RealRootOrPositiveSquare p → ∃ R > 0, ball p R ⊆ W) :
    ∃ (rad κ V₀ : ℝ), 0 < rad ∧ 0 < κ ∧
    ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r = r →
      a ≤ 1 → r ≤ 1 → A ≤ A₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      (r/a)/(Real.sqrt A*j^3) ≤ 1/κ →
      let q := (movingRealRows (realChartValue (S.signedProfile hr hj A e)) 0).2.2
      q ∈ ball p rad → (RealRootOrPositiveSquare p ∧ q ∈ W) ∨
        chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0 V₀ (6+2*(1+h)^2+((3+h)-2)) := by
  by_cases hex : RealRootOrPositiveSquare p
  · obtain ⟨rad,hrad,hsub⟩ := hW hex
    refine ⟨rad,1,0,hrad,zero_lt_one,?_⟩
    intro h d a c R J V ha x U F P S r j A hr hj hA e hPr ha₁ hr₁ hA₀ he hZ' hratio q hmem
    exact Or.inl ⟨hex,hsub hmem⟩
  have hpos := zero_lt_one.trans_le hp.1
  obtain ⟨hh,hs⟩ : (∀ y : Fin 2 → ℝ, y ≠ 0 → 0 < binaryQuarticValue p (y 0) (y 1)) ∧
      Squarefree (binaryQuarticPolynomial p) := by
    cases signed_quartic_model hpos hn with
    | realRoot e hu he => exact (hex (Or.inl ⟨e,hu,he⟩)).elim
    | squarefree hpos hs => exact ⟨hpos,hs⟩
    | square b k hk he => exact (hex (Or.inr ⟨b,k,hk,he⟩)).elim
  obtain ⟨b,C,ε,rad,V₀,hb,hC,hε,hrad,hV₀,hlocal⟩ :=
    signed_squarefree_quartic_neighborhood hpos hh hs hM ht hQ hG hZ
  refine ⟨rad,C/ε,max (2*B) ((δ^2/2)*max (max (M*b) (A₀*V₀)) (2*H^2)),hrad,div_pos hC hε,?_⟩
  intro h d a c R J V ha x U F P S r j A hr hj hA e hPr ha₁ hr₁ hA₀ he hZ' hratio q hmem
  have hτ : C*(r/a)/(Real.sqrt A*j^3) ≤ ε := by
    rw [mul_div_assoc]
    exact resolved_ratio hC hε hratio
  have hcert := hlocal S hr hj hA e hPr he hZ' hτ (by simpa only [mem_ball,dist_eq_norm] using hmem)
  apply Or.inr
  obtain ⟨y,k,hy,hy',hk,hf⟩ := hcert
  exact ⟨y,k,hy,hy',hk,hf.mono le_rfl (max_le_max_left _ (signed_parent_amplitude_bound
    ha ha₁ hr hr₁ hA hA₀ (mul_nonneg hM hb.le) hV₀.le))⟩


private theorem finite_upper_bound {α : Type*} (I : Finset α) (f : α → ℝ) :
    ∃ b : ℝ, ∀ i ∈ I, f i ≤ b :=
  ⟨∑ i ∈ I, |f i|, fun i hi ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i ↦ |f i|) (fun j _ ↦ abs_nonneg (f j)) hi)⟩

/-- Uniform in the parent scale, the sampled form, and the dyadic chart.
The returned centers all have a real zero or are squares of positive quadratics. -/
theorem finite_failed_signed_charts {M t Q G A₀ δ B H : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hA₀ : 0 < A₀) (hδ : 0 < δ)
    (W : (Fin 5 → ℝ) → Set (Fin 5 → ℝ))
    (hW : ∀ p ∈ quarticNonfloorSet, (∀ x y, 0 ≤ binaryQuarticValue p x y) →
      ¬IsFourthPowerQuartic p → RealRootOrPositiveSquare p → ∃ R > 0, ball p R ⊆ W p) :
    ∃ (I : Finset quarticNonfloorSet) (κ V₀ : ℝ), 0 < κ ∧
      (∀ p ∈ I, (∀ x y, 0 ≤ binaryQuarticValue p.val x y) ∧ ¬IsFourthPowerQuartic p.val ∧
        RealRootOrPositiveSquare p.val) ∧
      ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
        {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
        {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r = r →
        a ≤ 1 → r ≤ 1 → A ≤ A₀ → 1+j+|e| ≤ G → (r/a)/(Real.sqrt A*j^3) ≤ 1/κ →
        let q := (movingRealRows (realChartValue (S.signedProfile hr hj A e)) 0).2.2
        q ∈ quarticNonfloorSet → (∃ p ∈ I, q ∈ W p.val) ∨
          chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0 V₀ (6+2*(1+h)^2+((3+h)-2)) := by
  classical
  let Z := 1+Real.sqrt A₀*G^2
  have hZ : 0 < Z := by dsimp [Z]; positivity
  let Center := {p : Fin 5 → ℝ // p ∈ quarticNonfloorSet ∧ ∀ x y, 0 ≤ binaryQuarticValue p x y}
  choose rad κ cap hrad hκ hlocal using fun p : Center ↦
    local_failed_signed_chart (A₀ := A₀) (B := B) (H := H) p.property.1 p.property.2
      hM ht hQ hG hZ hδ (W p.val) (hW p.val p.property.1 p.property.2
        (quarticNonfloorSet_not_fourthPower p.property.1))
  let U₀ (p : Fin 5 → ℝ) : Set (Fin 5 → ℝ) :=
    if hp : p ∈ quarticNonfloorSet ∧ ∀ x y, 0 ≤ binaryQuarticValue p x y then
      ball p (rad ⟨p,hp⟩) else ∅
  obtain ⟨I,b,C,ε,hb,hC,hε,hcover⟩ := sampled_above_floor_charts hM ht hQ hG hZ U₀ (by
    intro p hp hn _ _
    exact ⟨rad ⟨p,hp,hn⟩,hrad _,by simp [U₀,hp,hn]⟩)
  let bound (p : quarticNonfloorSet) := if hn : ∀ x y, 0 ≤ binaryQuarticValue p.val x y then
    max (κ ⟨p.val,p.property,hn⟩) (cap ⟨p.val,p.property,hn⟩) else 0
  obtain ⟨D,hD⟩ := finite_upper_bound I bound
  let K := max (C/ε) D
  let V₀ := max (max (2*B) ((δ^2/2)*max (M*b) (2*H^2))) D
  have hK : 0 < K := (div_pos hC hε).trans_le (le_max_left ..)
  let I' := I.filter fun p ↦ (∀ x y, 0 ≤ binaryQuarticValue p.val x y) ∧ RealRootOrPositiveSquare p.val
  refine ⟨I',K,V₀,hK,?_,?_⟩
  · intro p hp
    obtain ⟨_,hn,hex⟩ := Finset.mem_filter.mp hp
    exact ⟨hn,quarticNonfloorSet_not_fourthPower p.property,hex⟩
  intro h d a c R J V ha x U F P S r j A hr hj hA e hPr ha₁ hr₁ hA' he hratio q hq
  have hZ' : Real.sqrt A*j^2 ≤ Z := by
    have hj₁ : j ≤ G := by linarith only [he,abs_nonneg e]
    apply le_trans _ (le_add_of_nonneg_left (zero_le_one' ℝ))
    exact mul_le_mul (Real.sqrt_le_sqrt hA') (pow_le_pow_left₀ hj.le hj₁ 2) (sq_nonneg _)
      (Real.sqrt_nonneg _)
  have hc : C*(r/a)/(Real.sqrt A*j^3) ≤ ε := by
    rw [mul_div_assoc]
    exact resolved_ratio hC hε (hratio.trans (one_div_le_one_div_of_le (div_pos hC hε) (le_max_left ..)))
  rcases hcover S hr hj hA e hPr he hZ' hc hq with ⟨p,hp,hn,_,_,hmem⟩ | ⟨k,hk,hcert⟩
  · let p' : Center := ⟨p.val,p.property,hn⟩
    have hh : max (κ p') (cap p') ≤ D := by simpa [p',bound,hn] using hD p hp
    have hβ := hratio.trans (one_div_le_one_div_of_le (hκ p') (((le_max_left ..).trans hh).trans (le_max_right ..)))
    have hcenter : p.val ∈ quarticNonfloorSet ∧ ∀ x y, 0 ≤ binaryQuarticValue p.val x y := ⟨p.property,hn⟩
    have hnear : q ∈ ball p.val (rad p') := by simpa only [U₀,dif_pos hcenter] using hmem
    rcases hlocal p' S hr hj hA e hPr ha₁ hr₁ hA' he hZ' hβ hnear with ⟨hex,hw⟩ | hcert
    · exact Or.inl ⟨p,Finset.mem_filter.mpr ⟨hp,hn,hex⟩,hw⟩
    · obtain ⟨y,k,hy,hy',hk,hf⟩ := hcert
      exact Or.inr ⟨y,k,hy,hy',hk,hf.mono le_rfl (((le_max_right ..).trans hh).trans (le_max_right ..))⟩
  · have hscale := signed_parent_factor_bound (δ := δ) ha ha₁
    have hbound := mul_le_mul_of_nonneg_right hscale (show 0 ≤ max (M*b) (2*H^2) from
      (mul_nonneg hM hb.le).trans (le_max_left ..))
    exact Or.inr ⟨0,_,le_rfl,le_rfl,by omega,hcert.mono le_rfl
      ((max_le_max_left _ hbound).trans (le_max_left ..))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
